'use strict';

/**
 * Ramanujan-DSP: Integer Coprime Periodicity Filterbank
 * Grounded in GPS Paper III Phase 11 & Lean Part VI (ramanujan_sum_orthogonality).
 *
 * Exact mathematical identity:
 *   The Ramanujan sum c_q(n) = sum_{1 <= a <= q, gcd(a,q)=1} cos(2*pi*a*n / q)
 *   is ALWAYS an exact integer, computable with ZERO floating-point sin/cos via
 *   Holder's identity:
 *     c_q(n) = mu(q / g) * phi(q) / phi(q / g),   where g = gcd(q, n).
 *
 *   Orthogonality theorem (Lean-verified in GPS Part VI):
 *     Over L = lcm(p, q) (or any multiple of lcm(1..Q)),
 *       sum_{n=0}^{L-1} c_p(n) * c_q(n) = 0   for p != q,
 *       sum_{n=0}^{L-1} c_q(n)^2        = L * phi(q).
 *
 * Engineering impact:
 *   Detects exact integer periods in noisy signals using ONLY integer multiply-accumulate
 *   (no complex FFT, no sin/cos, zero floating-point drift in the transform core).
 */

function gcd(a, b) {
  a = Math.abs(a);
  b = Math.abs(b);
  while (b !== 0) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a;
}

function lcm(a, b) {
  return (a / gcd(a, b)) * b;
}

function mobius(n) {
  if (n === 1) return 1;
  let mu = 1;
  let x = n;
  for (let p = 2; p * p <= x; p++) {
    if (x % p === 0) {
      x /= p;
      if (x % p === 0) return 0;
      mu = -mu;
    }
  }
  if (x > 1) mu = -mu;
  return mu;
}

function eulerPhi(n) {
  let result = n;
  let x = n;
  for (let p = 2; p * p <= x; p++) {
    if (x % p === 0) {
      while (x % p === 0) x /= p;
      result -= result / p;
    }
  }
  if (x > 1) result -= result / x;
  return result;
}

/**
 * Exact pure-integer Ramanujan sum c_q(n) via Holder's formula (zero sin/cos!).
 */
function ramanujanSumInt(q, n) {
  const g = gcd(q, n);
  const qDivG = q / g;
  const mu = mobius(qDivG);
  if (mu === 0) return 0;
  return mu * (eulerPhi(q) / eulerPhi(qDivG));
}

/**
 * Precompute exact integer filterbank table C[q][n mod q] for 1 <= q <= maxQ.
 */
function buildFilterbank(maxQ) {
  const bank = new Array(maxQ + 1);
  const phis = new Int32Array(maxQ + 1);
  for (let q = 1; q <= maxQ; q++) {
    phis[q] = eulerPhi(q);
    const row = new Int32Array(q);
    for (let n = 0; n < q; n++) {
      row[n] = ramanujanSumInt(q, n);
    }
    bank[q] = row;
  }
  return { maxQ, bank, phis };
}

/**
 * Compute exact integer Ramanujan subspace energy spectrum for an integer signal x[0..N-1].
 * For each candidate period q in [1..maxQ], projects x onto all phi(q) circular shifts of c_q
 * (or exact shift-invariant Ramanujan subspace energy):
 *   y_q(s) = sum_{n=0}^{N-1} x[n] * c_q((n - s) mod q)  (PURE INTEGER MAC!)
 *   Normalized energy E(q) = (1 / (N * phi(q)))^2 * sum_{s=0}^{q-1} y_q(s)^2  (exact rational or scaled int).
 */
function ramanujanSpectrum(signalInt, maxQ, fb = null) {
  const { bank, phis } = fb || buildFilterbank(maxQ);
  const N = signalInt.length;
  const energies = [];

  for (let q = 1; q <= maxQ; q++) {
    const row = bank[q];
    const phi = phis[q];
    // Fold signal modulo q first: O(N) pure integer additions!
    // Notice: sum_{n=0}^{N-1} x[n] * c_q(n - s) == sum_{r=0}^{q-1} fold[r] * c_q((r - s + q) % q)!!
    // That reduces projection cost from O(N * q) to O(N + q^2) with ZERO loss of exactness!!
    const fold = new Float64Array(q); // exact integer up to 2^53
    for (let n = 0; n < N; n++) {
      fold[n % q] += signalInt[n];
    }

    let energySq = 0;
    for (let s = 0; s < q; s++) {
      let dot = 0;
      for (let r = 0; r < q; r++) {
        let idx = r - s;
        if (idx < 0) idx += q;
        dot += fold[r] * row[idx];
      }
      energySq += dot * dot;
    }
    // Exact subspace energy normalized by q * (N * phi(q))^2 / phi(q) = q * N^2 * phi(q)
    const normEnergy = energySq / (q * N * N * phi);
    energies.push({ q, phi, energy: normEnergy });
  }

  return energies;
}

/**
 * Verify exact Lean Part VI orthogonality & coprime multiplicativity directly on integers.
 */
function verifyIdentities(maxQ = 20) {
  let orthoChecks = 0;
  let multChecks = 0;
  for (let p = 1; p <= maxQ; p++) {
    for (let q = p; q <= maxQ; q++) {
      const L = lcm(p, q);
      let dot = 0;
      for (let n = 0; n < L; n++) dot += ramanujanSumInt(p, n) * ramanujanSumInt(q, n);
      const expected = p === q ? L * eulerPhi(p) : 0;
      if (dot !== expected) {
        throw new Error(`Orthogonality failed for p=${p}, q=${q}: got ${dot}, expected ${expected}`);
      }
      orthoChecks++;

      if (gcd(p, q) === 1) {
        for (let n = 0; n < 12; n++) {
          if (ramanujanSumInt(p * q, n) !== ramanujanSumInt(p, n) * ramanujanSumInt(q, n)) {
            throw new Error(`Coprime multiplicativity failed for p=${p}, q=${q}, n=${n}`);
          }
          multChecks++;
        }
      }
    }
  }
  return { orthoChecks, multChecks };
}

module.exports = {
  gcd,
  lcm,
  mobius,
  eulerPhi,
  ramanujanSumInt,
  buildFilterbank,
  ramanujanSpectrum,
  verifyIdentities
};
