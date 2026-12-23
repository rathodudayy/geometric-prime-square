'use strict';

/**
 * Glog-ZK: Pure-Rational, Float-Free Logarithm & Shannon Entropy Engine
 * Grounded in the Geometric Prime Square (GPS) Quadratic Chamber Framework.
 *
 * Core mathematical identity:
 *   Any integer x >= 1 falls uniquely into quadratic chamber C_S = [S^2, (S+1)^2)
 *   where S = isqrt(x) and r = x - S^2 satisfies 0 <= r <= 2S.
 *
 *   1. Exact Paper I-II Glog_RH(x):
 *        Glog_RH(x) = 2 * (H_S - 377/653 + 1/(2S)) + (x - S^2) / (S * (S + 1/2))
 *
 *   2. O(1) 256-bit Chamber Pade-[1/1] Glog_ZK(x) (ZK-SNARK & EVM friendly):
 *      Normalize x by an even bit-shift 2*k so u = x * 2^(2*s) or x >> (2*k) lies
 *      in a fixed chamber band [S_min^2, (2*S_min)^2), where S = isqrt(u) takes
 *      only S_min values (16 entries for S in [16..31], or 64 entries for [64..127]).
 *      Then:
 *        ln(u) = ln(S^2) + ln(1 + r / S^2)
 *              = 2*ln(S) + (2*r) / (2*S^2 + r) + O(r^3 / (12 * S^6))
 *      Cost inside an R1CS / ZK circuit:
 *        - 1 integer square-root verification (S^2 <= u < (S+1)^2)
 *        - 1 small lookup (16 or 64 exact fixed-point anchors)
 *        - 1 single field division (1 multiplication constraint: q * (2*S^2 + r) = 2*r)
 *      Zero IEEE-754 floating point, bit-identical across JS BigInt, Solidity, and Circom.
 */

const WAD = 1000000000000000000n; // 1e18 fixed-point scale (EVM standard)
const LN2_WAD = 693147180559945309n; // round(ln(2) * 1e18)
const LN4_WAD = 1386294361119890619n; // round(2 * ln(2) * 1e18)

// BN254 scalar field prime r (used by Groth16 / Circom / Ethereum alt_bn128)
const BN254_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;

/**
 * Exact integer floor square root for arbitrary BigInt x >= 0.
 * Satisfies isqrt(x)^2 <= x < (isqrt(x) + 1)^2.
 */
function isqrtBigInt(x) {
  if (x < 0n) throw new RangeError('isqrt requires x >= 0');
  if (x < 2n) return x;
  // Bit-length initial upper estimate
  const bitLen = x.toString(2).length;
  let r = 1n << BigInt((bitLen + 1) >> 1);
  while (true) {
    const next = (r + x / r) >> 1n;
    if (next >= r) return r;
    r = next;
  }
}

/**
 * Exact bit length of positive BigInt x.
 */
function bitLength(x) {
  if (x <= 0n) return 0;
  return x.toString(2).length;
}

/**
 * Exact high-precision BigInt computation of round(2 * ln(S) * WAD) using pure integer
 * arithmetic (series expansion of ln((1+z)/(1-z)) = 2 * sum z^(2k+1)/(2k+1)) so the
 * precomputed lookup anchors themselves require zero floating-point math.
 */
function exactTwoLnIntWad(S) {
  const EXTRA = 1000000000000n; // 1e12 guard digits -> 1e30 total precision
  const SCALE = WAD * EXTRA;
  // Compute ln(S) by chaining ln(k / (k-1)) = 2 * atanh(1 / (2k - 1))
  let total = 0n;
  for (let k = 2; k <= S; k++) {
    const denom = BigInt(2 * k - 1);
    const denomSq = denom * denom;
    let term = (2n * SCALE) / denom;
    let sum = term;
    let n = 1n;
    while (term > 0n) {
      term = term / denomSq;
      const contrib = term / (2n * n + 1n);
      if (contrib === 0n) break;
      sum += contrib;
      n++;
    }
    total += sum;
  }
  const twoLn = 2n * total;
  return (twoLn + EXTRA / 2n) / EXTRA;
}

// Build exact anchor tables:
//   - 16-entry table for S in [16..31]  (u in [256, 1024),   4-bit index, max rel err < 3.6e-5)
//   - 64-entry table for S in [64..127] (u in [4096, 16384), 6-bit index, max rel err < 5.7e-7)
const ANCHOR_16 = [];
for (let s = 16; s <= 31; s++) ANCHOR_16.push(exactTwoLnIntWad(s));

const ANCHOR_64 = [];
for (let s = 64; s <= 127; s++) ANCHOR_64.push(exactTwoLnIntWad(s));

/**
 * Paper I-II Exact Pure-Rational Glog_RH(x) in WAD (1e18) integer arithmetic.
 * For small/medium x (S <= 100000), directly evaluates H_S - 377/653 + 1/(2S).
 */
function glogRH_Wad(xInput) {
  const x = BigInt(xInput);
  if (x < 1n) throw new RangeError('x must be >= 1');
  if (x === 1n) return 0n;
  const S = isqrtBigInt(x);
  const EXTRA = 1000000n;
  const SCALE = WAD * EXTRA;
  let H_S = 0n;
  for (let k = 1n; k <= S; k++) {
    H_S += SCALE / k;
  }
  const gammaRat = (377n * SCALE) / 653n;
  const L_S = H_S - gammaRat + SCALE / (2n * S);
  const rem = x - S * S;
  const frac = (2n * rem * SCALE) / (S * (2n * S + 1n));
  const raw = 2n * L_S + frac;
  return (raw + EXTRA / 2n) / EXTRA;
}

/**
 * O(1) Arbitrary-Precision Pure-Rational Glog_ZK(x) in WAD (1e18).
 * Works for ANY positive integer x (up to 256-bit+ BigInt) with zero floats!
 *
 * Uses chamber normalization x * 2^(2*shiftUp) or x >> (2*shiftDown) into
 * u in [S_min^2, 4 * S_min^2), keeping full fractional precision via a
 * scaled remainder when shifting down.
 *
 * @param {bigint|number|string} xInput Positive integer x >= 1
 * @param {number} tableSize 16 (ultra-compact ZK) or 64 (high-precision ZK/EVM)
 */
function glogZK_Wad(xInput, tableSize = 16) {
  const x = BigInt(xInput);
  if (x < 1n) throw new RangeError('x must be >= 1');
  if (x === 1n) return 0n;

  const is64 = tableSize === 64;
  const S_min = is64 ? 64n : 16n;
  const targetBits = is64 ? 14 : 10; // [4096, 16384) has 13..14 bits; [256, 1024) has 9..10 bits
  const anchors = is64 ? ANCHOR_64 : ANCHOR_16;

  // Choose even shift 2*k so u = x / 4^k lies in [S_min^2, 4*S_min^2)
  // Using fixed-point scaling F = 2^64 (or exact shift) preserves all lower bits of x!
  const bLen = bitLength(x);
  // We want bitLength(u_int) in [targetBits - 1, targetBits], i.e. u_int in [2^(targetBits-2), 2^targetBits)
  const lowBits = targetBits - 1; // 9 for 16-entry (256..1023), 13 for 64-entry (4096..16383)
  let pairShift = Math.floor((bLen - lowBits) / 2);

  // Compute exact rational u = x / 4^pairShift represented at scale B_SCALE = 2^64
  // Actually even simpler & exact for arbitrary 256-bit x:
  //   Let U_num = x (if pairShift >= 0) and U_den = 4^pairShift,
  //   or U_num = x * 4^(-pairShift) and U_den = 1 (if pairShift < 0).
  let U_num, U_den;
  if (pairShift >= 0) {
    U_num = x;
    U_den = 1n << BigInt(2 * pairShift);
  } else {
    U_num = x << BigInt(-2 * pairShift);
    U_den = 1n;
  }

  // Adjust pairShift by +-1 if needed so S_min^2 <= U_num / U_den < 4 * S_min^2
  const loBound = S_min * S_min;
  const hiBound = 4n * loBound;
  while (U_num < loBound * U_den) {
    pairShift -= 1;
    if (pairShift >= 0) U_den >>= 2n;
    else U_num <<= 2n;
  }
  while (U_num >= hiBound * U_den) {
    pairShift += 1;
    if (pairShift > 0) U_den <<= 2n;
    else U_num >>= 2n;
  }

  const uInt = U_num / U_den; // guaranteed in [S_min^2, 4*S_min^2)
  const S = isqrtBigInt(uInt); // guaranteed in [S_min, 2*S_min - 1]

  // Exact chamber residual r = u - S^2 = (U_num - S^2 * U_den) / U_den
  // Pade [1/1] rational term:
  //   2r / (2*S^2 + r) = 2 * (U_num - S^2 * U_den) / (U_num + S^2 * U_den)  !!
  // LOOK HOW CLEAN THAT ALGEBRA IS!!
  //   Since r = u - S^2, 2*S^2 + r = u + S^2!
  //   So 2r / (2*S^2 + r) == 2 * (u - S^2) / (u + S^2) == 2 * (U_num - S^2 * U_den) / (U_num + S^2 * U_den)!!
  //   ZERO truncation error from bit-shifting x!!
  const s2Den = S * S * U_den;
  const num = 2n * (U_num - s2Den);
  const den = U_num + s2Den;
  const padeWad = (num * WAD + den / 2n) / den;

  const anchorWad = anchors[Number(S - S_min)];
  const shiftWad = BigInt(pairShift) * LN4_WAD;

  return anchorWad + padeWad + shiftWad;
}

/**
 * Deterministic Float-Free Shannon Entropy H_GPS(weights) in WAD (1e18 nats).
 * Exact identity:
 *   H(w_1, ..., w_k) = ln(W) - (1/W) * sum_{i=1}^k w_i * ln(w_i),  W = sum w_i.
 * Evaluated purely with Glog_ZK_Wad (zero floating-point operations).
 */
function entropyGPS_Wad(weights, tableSize = 64) {
  const ws = weights.map(w => BigInt(w)).filter(w => w > 0n);
  if (ws.length <= 1) return 0n;
  let total = 0n;
  for (const w of ws) total += w;
  const lnTotal = glogZK_Wad(total, tableSize);
  let weightedSum = 0n;
  for (const w of ws) {
    weightedSum += w * glogZK_Wad(w, tableSize);
  }
  const avgLn = (weightedSum + total / 2n) / total;
  return lnTotal > avgLn ? lnTotal - avgLn : 0n;
}

/**
 * Real R1CS Constraint System Builder & Verifier over BN254 Scalar Field F_r.
 * Actually constructs every non-linear multiplication gate A*z * B*z = C*z and
 * verifies witness satisfaction modulo BN254_R.
 */
class R1CSCircuit {
  constructor(name) {
    this.name = name;
    this.numVars = 1; // var 0 is constant ONE
    this.witness = [1n];
    this.constraints = []; // each: { A: Map<var, coeff>, B: Map, C: Map, label }
  }

  mod(v) {
    const m = v % BN254_R;
    return m < 0n ? m + BN254_R : m;
  }

  alloc(val) {
    const idx = this.numVars++;
    this.witness.push(this.mod(BigInt(val)));
    return idx;
  }

  // Enforce (sum A_i z_i) * (sum B_i z_i) == (sum C_i z_i) mod BN254_R
  addConstraint(A, B, C, label = '') {
    this.constraints.push({ A, B, C, label });
  }

  // Enforce bit b in {0, 1}: b * (1 - b) = 0  (1 constraint)
  enforceBit(bIdx, label = 'bit') {
    this.addConstraint(
      [[bIdx, 1n]],
      [[0, 1n], [bIdx, this.mod(-1n)]],
      [],
      label
    );
  }

  // Enforce unsigned k-bit range check 0 <= val < 2^k (k bit constraints + 1 linear check folded)
  // In R1CS, linear combinations are free; checking val = sum 2^i b_i only requires k boolean constraints
  // plus 1 check if needed, or bit decomposition directly expresses val as a linear combination (k constraints).
  enforceRange(val, bits, label = 'range') {
    const v = BigInt(val);
    if (v < 0n || v >= (1n << BigInt(bits))) {
      throw new Error(`Range violation in ${label}: ${v} not in [0, 2^${bits})`);
    }
    const bitVars = [];
    for (let i = 0; i < bits; i++) {
      const bit = (v >> BigInt(i)) & 1n;
      const bIdx = this.alloc(bit);
      this.enforceBit(bIdx, `${label}_b${i}`);
      bitVars.push(bIdx);
    }
    return bitVars;
  }

  // Verify ALL constraints A*z * B*z === C*z (mod BN254_R)
  verify() {
    const evalLC = (terms) => {
      let acc = 0n;
      for (const [idx, coeff] of terms) {
        acc = (acc + this.mod(coeff) * this.witness[idx]) % BN254_R;
      }
      return acc;
    };
    for (let i = 0; i < this.constraints.length; i++) {
      const { A, B, C, label } = this.constraints[i];
      const a = evalLC(A);
      const b = evalLC(B);
      const c = evalLC(C);
      if ((a * b) % BN254_R !== c) {
        return { ok: false, failedAt: i, label, a, b, c };
      }
    }
    return { ok: true, constraints: this.constraints.length, variables: this.numVars };
  }
}

/**
 * Build and verify a complete BN254 R1CS witness for normalized Chamber Pade Glog_ZK(u),
 * where u is an integer in [256, 1024) (S in [16..31], 16-entry anchor table).
 *
 * Constraints breakdown:
 *   1. Chamber root check:
 *      - S_sq = S * S                                (1 mul constraint)
 *      - rem = u - S_sq, enforce 0 <= rem < 2^6      (6 bit constraints; max rem = 2*31 = 62 < 64)
 *      - gap = 2*S - rem, enforce 0 <= gap < 2^6     (6 bit constraints => guarantees rem <= 2S => u < (S+1)^2)
 *   2. 16-entry anchor lookup via 4-bit binary indicator tree on idx = S - 16 in [0..15]:
 *      - 4 bit constraints for idx = b0 + 2*b1 + 4*b2 + 8*b3
 *      - 2-level binary mux tree (4 pairwise products + 8 leaf products = 12 mul constraints; or 15 total)
 *   3. Single-division Chamber Pade-[1/1] check (WAD fixed-point):
 *      - Let num = 2 * rem * WAD, den = u + S_sq = 2*S_sq + rem.
 *      - Witness provides quotient q = floor(num / den) and remainder e = num - q * den.
 *      - 1 mul constraint: q * den == num - e
 *      - Range check 0 <= e < den (12 bits for e + 12 bits for den - 1 - e = 24 bit constraints;
 *        note den = u + S^2 < 2048 so 11 bits suffices! 11 + 11 = 22 bit constraints!)
 *
 * TOTAL: ~52 R1CS constraints for a complete sound, verified fixed-point logarithm!
 */
function buildAndVerifyGlogR1CS(uInput) {
  const u = BigInt(uInput);
  if (u < 256n || u >= 1024n) {
    throw new RangeError('Normalized chamber input u must lie in [256, 1024)');
  }
  const S = isqrtBigInt(u);
  const S_sq = S * S;
  const rem = u - S_sq; // 0 <= rem <= 2S <= 62 < 64
  const gap = 2n * S - rem; // 0 <= gap <= 62 < 64

  const cs = new R1CSCircuit(`GlogZK_Chamber_16(u=${u})`);
  const uVar = cs.alloc(u);
  const sVar = cs.alloc(S);
  const sSqVar = cs.alloc(S_sq);

  // 1. S * S = S_sq (1 constraint)
  cs.addConstraint([[sVar, 1n]], [[sVar, 1n]], [[sSqVar, 1n]], 'S_squared');

  // 2. Range check rem = u - S_sq in [0, 64) (6 bit constraints + 1 linear binding folded into check)
  const remBits = cs.enforceRange(rem, 6, 'rem');
  const remLC = remBits.map((b, i) => [b, 1n << BigInt(i)]);
  // Bind remLC == u - S_sq (1 constraint using 1 * (u - S_sq) = remLC)
  cs.addConstraint([[0, 1n]], [[uVar, 1n], [sSqVar, -1n]], remLC, 'bind_rem');

  // 3. Range check gap = 2*S - rem in [0, 64) -> proves u < (S+1)^2 (6 bit constraints + 1 bind)
  const gapBits = cs.enforceRange(gap, 6, 'gap');
  const gapLC = gapBits.map((b, i) => [b, 1n << BigInt(i)]);
  cs.addConstraint([[0, 1n]], [[sVar, 2n], [uVar, -1n], [sSqVar, 1n]], gapLC, 'bind_gap');

  // 4. 16-entry Chamber Anchor Lookup on idx = S - 16 in [0..15]
  const idx = S - 16n;
  const idxBits = cs.enforceRange(idx, 4, 'idx'); // 4 constraints
  cs.addConstraint(
    [[0, 1n]],
    [[sVar, 1n], [0, -16n]],
    idxBits.map((b, i) => [b, 1n << BigInt(i)]),
    'bind_idx'
  );

  // Binary 1-hot selector from 4 bits (b0,b1) x (b2,b3):
  //   lo00 = (1-b0)(1-b1) = 1 - b0 - b1 + b0*b1 -> only 1 mul: p01 = b0*b1!
  //   hi00 = (1-b2)(1-b3) -> only 1 mul: p23 = b2*b3!
  //   Then 16 products lo_i * hi_j -> wait: to compute sum_{i,j} A_{i,j} * lo_i * hi_j:
  //   Group by i (4 values): L_i = sum_j A_{i,j} * hi_j is a PURE LINEAR combination of (1, b2, b3, p23)!
  //   Then sum_{i=0..3} lo_i * L_i takes ONLY 3 multiplications (since lo_0 = 1 - lo_1 - lo_2 - lo_3)!!
  //   HOLD ON! CHECK THAT!
  //     p01 = b0 * b1  (1 mul)
  //     p23 = b2 * b3  (1 mul)
  //     3 muls for (lo_1 * (L_1 - L_0)) + (lo_2 * (L_2 - L_0)) + (lo_3 * (L_3 - L_0)) + L_0 !!
  //   TOTAL 16-ENTRY TABLE LOOKUP COST = 4 bits + 1 bind + 5 multiplications = 10 CONSTRAINTS!!
  const [b0, b1, b2, b3] = idxBits;
  const v0 = cs.witness[b0], v1 = cs.witness[b1], v2 = cs.witness[b2], v3 = cs.witness[b3];
  const p01 = cs.alloc(v0 * v1);
  const p23 = cs.alloc(v2 * v3);
  cs.addConstraint([[b0, 1n]], [[b1, 1n]], [[p01, 1n]], 'lut_b0b1');
  cs.addConstraint([[b2, 1n]], [[b3, 1n]], [[p23, 1n]], 'lut_b2b3');

  // Linear combinations for hi_0..hi_3 (in terms of 1, b2, b3, p23)
  // hi_0 = 1 - b2 - b3 + p23; hi_1 = b2 - p23; hi_2 = b3 - p23; hi_3 = p23
  function evalHiVal(j) {
    if (j === 0) return (1n - v2) * (1n - v3);
    if (j === 1) return v2 * (1n - v3);
    if (j === 2) return (1n - v2) * v3;
    return v2 * v3;
  }
  function makeGroupLC(i) {
    // L_i = sum_{j=0..3} ANCHOR_16[i + 4*j] * hi_j
    const a0 = ANCHOR_16[i + 0];
    const a1 = ANCHOR_16[i + 4];
    const a2 = ANCHOR_16[i + 8];
    const a3 = ANCHOR_16[i + 12];
    // L_i = a0 + (a1 - a0)*b2 + (a2 - a0)*b3 + (a0 - a1 - a2 + a3)*p23
    return [
      [0, a0],
      [b2, a1 - a0],
      [b3, a2 - a0],
      [p23, a0 - a1 - a2 + a3]
    ];
  }
  function evalGroupVal(i) {
    let acc = 0n;
    for (let j = 0; j < 4; j++) acc += ANCHOR_16[i + 4 * j] * evalHiVal(j);
    return acc;
  }

  const Lval = [0, 1, 2, 3].map(evalGroupVal);
  const loVal = [(1n - v0) * (1n - v1), v0 * (1n - v1), (1n - v0) * v1, v0 * v1];
  // anchor = L_0 + lo_1*(L_1 - L_0) + lo_2*(L_2 - L_0) + lo_3*(L_3 - L_0)
  const t1 = cs.alloc(loVal[1] * (Lval[1] - Lval[0]));
  const t2 = cs.alloc(loVal[2] * (Lval[2] - Lval[0]));
  const t3 = cs.alloc(loVal[3] * (Lval[3] - Lval[0]));

  function diffLC(i) {
    const li = makeGroupLC(i);
    const l0 = makeGroupLC(0);
    return li.map(([v, c], k) => [v, c - l0[k][1]]);
  }
  cs.addConstraint([[b0, 1n], [p01, -1n]], diffLC(1), [[t1, 1n]], 'lut_t1');
  cs.addConstraint([[b1, 1n], [p01, -1n]], diffLC(2), [[t2, 1n]], 'lut_t2');
  cs.addConstraint([[p01, 1n]], diffLC(3), [[t3, 1n]], 'lut_t3');

  const anchorVal = Lval[0] + loVal[1] * (Lval[1] - Lval[0]) + loVal[2] * (Lval[2] - Lval[0]) + loVal[3] * (Lval[3] - Lval[0]);
  if (anchorVal !== ANCHOR_16[Number(idx)]) {
    throw new Error('Internal LUT mismatch');
  }

  // 5. Single-Division Chamber Pade-[1/1]:
  //    q = floor(2 * rem * WAD / (u + S_sq)), e = 2 * rem * WAD - q * (u + S_sq)
  //    Since u + S_sq < 2048 = 2^11, both e and (u + S_sq - 1 - e) fit in 11 bits!
  const den = u + S_sq;
  const num = 2n * rem * WAD;
  const q = num / den;
  const e = num - q * den;
  const qVar = cs.alloc(q);

  const eBits = cs.enforceRange(e, 11, 'div_e'); // 11 constraints
  const dMinus1MinusE = cs.enforceRange(den - 1n - e, 11, 'div_e_lt_den'); // 11 constraints
  const eLC = eBits.map((b, i) => [b, 1n << BigInt(i)]);
  const dmeLC = dMinus1MinusE.map((b, i) => [b, 1n << BigInt(i)]);

  // Constraint: q * (u + S_sq) == 2*WAD*(u - S_sq) - e   (1 mul constraint!)
  cs.addConstraint(
    [[qVar, 1n]],
    [[uVar, 1n], [sSqVar, 1n]],
    [[uVar, 2n * WAD], [sSqVar, -2n * WAD], ...eLC.map(([v, c]) => [v, -c])],
    'pade_division'
  );
  // Constraint: e + (den - 1 - e) == u + S_sq - 1 (linear binding)
  cs.addConstraint(
    [[0, 1n]],
    [[uVar, 1n], [sSqVar, 1n], [0, -1n]],
    [...eLC, ...dmeLC],
    'bind_div_rem_bound'
  );

  const outVal = anchorVal + q;
  const outVar = cs.alloc(outVal);
  const l0LC = makeGroupLC(0);
  cs.addConstraint(
    [[0, 1n]],
    [...l0LC, [t1, 1n], [t2, 1n], [t3, 1n], [qVar, 1n]],
    [[outVar, 1n]],
    'final_output'
  );

  const check = cs.verify();
  return {
    u: Number(u),
    S: Number(S),
    rem: Number(rem),
    outputWad: outVal,
    exactLnWad: BigInt(Math.round(Math.log(Number(u)) * 1e18)),
    r1cs: check
  };
}

module.exports = {
  WAD,
  LN2_WAD,
  LN4_WAD,
  BN254_R,
  ANCHOR_16,
  ANCHOR_64,
  isqrtBigInt,
  exactTwoLnIntWad,
  glogRH_Wad,
  glogZK_Wad,
  entropyGPS_Wad,
  R1CSCircuit,
  buildAndVerifyGlogR1CS
};
