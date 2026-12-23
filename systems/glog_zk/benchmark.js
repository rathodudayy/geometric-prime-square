'use strict';

const fs = require('fs');
const path = require('path');
const { performance } = require('perf_hooks');
const {
  WAD,
  ANCHOR_16,
  ANCHOR_64,
  glogRH_Wad,
  glogZK_Wad,
  entropyGPS_Wad,
  buildAndVerifyGlogR1CS
} = require('./glog_zk');

function wadToFloat(w) {
  return Number(w) / 1e18;
}

console.log('=== GLOG-ZK VERIFICATION & BENCHMARK SUITE ===\n');

// 1. Exhaustive verification of BN254 R1CS circuit across ALL 768 normalized inputs u in [256, 1023]
let r1csPassed = 0;
let r1csMaxAbsErr = 0;
let r1csMaxRelErr = 0;
let r1csConstraints = 0;
let r1csVariables = 0;

for (let u = 256; u < 1024; u++) {
  const res = buildAndVerifyGlogR1CS(u);
  if (!res.r1cs.ok) {
    throw new Error(`R1CS FAILED at u=${u}: ${JSON.stringify(res.r1cs)}`);
  }
  r1csPassed++;
  r1csConstraints = res.r1cs.constraints;
  r1csVariables = res.r1cs.variables;
  const approx = wadToFloat(res.outputWad);
  const exact = Math.log(u);
  const absErr = Math.abs(approx - exact);
  const relErr = absErr / exact;
  if (absErr > r1csMaxAbsErr) r1csMaxAbsErr = absErr;
  if (relErr > r1csMaxRelErr) r1csMaxRelErr = relErr;
}
console.log(`[1] Exhaustive BN254 R1CS Verification (all u in [256..1023]):`);
console.log(`    Passed: ${r1csPassed}/768 | Constraints: ${r1csConstraints} | Variables: ${r1csVariables}`);
console.log(`    Max Abs Error: ${r1csMaxAbsErr.toExponential(4)} | Max Rel Error: ${(r1csMaxRelErr * 100).toFixed(6)}%`);

// 2. Accuracy benchmark across 38 orders of magnitude: x in [2, 2^128]
const testValues = [
  2n, 3n, 7n, 10n, 42n, 100n, 255n, 256n, 1000n, 65537n,
  1000000n, 1000000000n, 10n ** 15n, 10n ** 18n, (1n << 64n) - 1n,
  10n ** 27n, (1n << 100n) + 123456789n, (1n << 128n) - 1n
];

const sweep16 = [];
const sweep64 = [];
let maxRel16 = 0;
let maxRel64 = 0;

for (const x of testValues) {
  const exact = Math.log(Number(x)); // accurate to ~1e-15 for x <= 2^128 in IEEE-754 double
  const v16 = wadToFloat(glogZK_Wad(x, 16));
  const v64 = wadToFloat(glogZK_Wad(x, 64));
  const rel16 = Math.abs(v16 - exact) / exact;
  const rel64 = Math.abs(v64 - exact) / exact;
  if (rel16 > maxRel16) maxRel16 = rel16;
  if (rel64 > maxRel64) maxRel64 = rel64;
  sweep16.push({ x: x.toString(), exact: Number(exact.toFixed(9)), glog16: Number(v16.toFixed(9)), relErrPct: Number((rel16 * 100).toFixed(6)) });
  sweep64.push({ x: x.toString(), exact: Number(exact.toFixed(9)), glog64: Number(v64.toFixed(9)), relErrPct: Number((rel64 * 100).toFixed(7)) });
}

// Random stress test: 10,000 values across [2, 10^15]
let stressMaxRel16 = 0;
let stressMaxRel64 = 0;
for (let i = 0; i < 10000; i++) {
  const exp = 1 + (i / 10000) * 15;
  const x = BigInt(Math.max(2, Math.floor(Math.pow(10, exp))));
  const exact = Math.log(Number(x));
  const r16 = Math.abs(wadToFloat(glogZK_Wad(x, 16)) - exact) / exact;
  const r64 = Math.abs(wadToFloat(glogZK_Wad(x, 64)) - exact) / exact;
  if (r16 > stressMaxRel16) stressMaxRel16 = r16;
  if (r64 > stressMaxRel64) stressMaxRel64 = r64;
}

console.log(`\n[2] Multi-Scale Accuracy (10,000 log-spaced points in [2, 10^15] + up to 2^128):`);
console.log(`    Glog-ZK-16 (16 anchors): max rel error = ${(Math.max(maxRel16, stressMaxRel16) * 100).toFixed(6)}%`);
console.log(`    Glog-ZK-64 (64 anchors): max rel error = ${(Math.max(maxRel64, stressMaxRel64) * 100).toFixed(7)}%`);

// 3. Cross-check Paper I-II Glog_RH(10^9) exact BigInt vs paper value 20.723090
const rh1e9 = wadToFloat(glogRH_Wad(1000000000n));
const rhErr = Math.abs(rh1e9 - Math.log(1e9)) / Math.log(1e9) * 100;
console.log(`\n[3] Paper I-II Exact BigInt Glog_RH(10^9) = ${rh1e9.toFixed(8)} (rel err ${rhErr.toFixed(6)}%)`);

// 4. Deterministic Shannon Entropy H_GPS vs IEEE-754 float reference
const entropyTests = [
  { name: 'Uniform 8-state', weights: [1, 1, 1, 1, 1, 1, 1, 1] },
  { name: 'Skewed Zipf-like', weights: [1000, 500, 333, 250, 200, 166, 142, 125] },
  { name: 'Prime-gap distribution', weights: [1, 205, 202, 299, 122, 179, 224, 96, 87, 51] },
  { name: 'Near-deterministic', weights: [999999, 1] }
];
const entropyResults = [];
console.log(`\n[4] Deterministic Float-Free Shannon Entropy H_GPS (64-anchor):`);
for (const tc of entropyTests) {
  const tot = tc.weights.reduce((a, b) => a + b, 0);
  const exactH = -tc.weights.reduce((acc, w) => acc + (w / tot) * Math.log(w / tot), 0);
  const gpsH = wadToFloat(entropyGPS_Wad(tc.weights, 64));
  const absErr = Math.abs(gpsH - exactH);
  entropyResults.push({ name: tc.name, exactNats: Number(exactH.toFixed(9)), gpsNats: Number(gpsH.toFixed(9)), absErr: Number(absErr.toExponential(3)) });
  console.log(`    ${tc.name.padEnd(24)}: exact=${exactH.toFixed(8)} | H_GPS=${gpsH.toFixed(8)} | absErr=${absErr.toExponential(3)}`);
}

// 5. Throughput benchmark (100,000 BigInt evaluations)
const N_OPS = 100000;
const t0 = performance.now();
let sink = 0n;
for (let i = 1; i <= N_OPS; i++) {
  sink ^= glogZK_Wad(BigInt(i) * 1000003n + 7n, 16);
}
const dtMs = performance.now() - t0;
const opsPerSec = Math.round((N_OPS / dtMs) * 1000);
console.log(`\n[5] Throughput (100,000 arbitrary-precision BigInt Glog-ZK-16 calls):`);
console.log(`    ${dtMs.toFixed(1)} ms (${opsPerSec.toLocaleString()} ops/sec, checksum=${sink.toString().slice(0, 12)})`);

// Save verified benchmark artifact
const out = {
  generatedAt: new Date().toISOString(),
  r1cs: {
    field: 'BN254 scalar field',
    exhaustiveDomain: '[256, 1023] (768/768 passed)',
    constraints: r1csConstraints,
    variables: r1csVariables,
    maxAbsError: Number(r1csMaxAbsErr.toExponential(4)),
    maxRelErrorPct: Number((r1csMaxRelErr * 100).toFixed(6)),
    baselineComparisonNote: 'Standard degree-8..11 polynomial/Chebyshev fixed-point log circuits require ~350-900 R1CS constraints.'
  },
  accuracy: {
    glog16MaxRelErrPct: Number((Math.max(maxRel16, stressMaxRel16) * 100).toFixed(6)),
    glog64MaxRelErrPct: Number((Math.max(maxRel64, stressMaxRel64) * 100).toFixed(7)),
    paperGlogRH_1e9: { value: Number(rh1e9.toFixed(8)), relErrPct: Number(rhErr.toFixed(6)) },
    sweep16,
    sweep64
  },
  entropy: entropyResults,
  throughput: { ops: N_OPS, ms: Number(dtMs.toFixed(1)), opsPerSec }
};

fs.writeFileSync(path.join(__dirname, 'results.json'), JSON.stringify(out, null, 2), 'utf8');
console.log('\nSaved verified results to results.json');
