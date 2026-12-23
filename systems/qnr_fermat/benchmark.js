'use strict';

const fs = require('fs');
const path = require('path');
const { performance } = require('perf_hooks');
const {
  analyzeChamber,
  naiveFermat,
  qnrFermatAudit,
  nextPrime
} = require('./qnr_fermat');

console.log('=== QNR-FERMAT CLOSE-PRIME RSA AUDITOR BENCHMARK ===\n');

// Build deterministic synthetic weak RSA keys across 512-bit, 1024-bit, and 2048-bit sizes
// with controlled close-prime gaps |p - q| so the Fermat offset k = (q-p)^2 / (8*sqrt(N))
// spans from ~10,000 up to ~1,000,000+ steps!
function makeWeakRSA(bits, targetOffsetK, seedOffset) {
  const halfBits = bits / 2;
  // Deterministic high-bit prime p
  const base = (1n << BigInt(halfBits - 1)) + (3n << BigInt(halfBits - 3)) + BigInt(seedOffset);
  const p = nextPrime(base);
  // Target delta = q - p ~= sqrt(8 * p * targetOffsetK)
  // Using BigInt isqrt on 8 * p * targetOffsetK
  const targetSq = 8n * p * BigInt(targetOffsetK);
  let r = 1n << BigInt(Math.ceil(targetSq.toString(2).length / 2));
  while (true) {
    const next = (r + targetSq / r) >> 1n;
    if (next >= r) break;
    r = next;
  }
  const q = nextPrime(p + r);
  return { bits, p, q, N: p * q, gapBits: (q - p).toString(2).length };
}

const cases = [
  { label: 'RSA-512 (close primes, ~50K steps)', bits: 512, kTarget: 50000, seed: 100003 },
  { label: 'RSA-1024 (close primes, ~100K steps)', bits: 1024, kTarget: 100000, seed: 200009 },
  { label: 'RSA-2048 (close primes, ~50K steps)', bits: 2048, kTarget: 50000, seed: 300017 },
  { label: 'RSA-2048 (wider gap, ~500K steps)', bits: 2048, kTarget: 500000, seed: 400031 }
];

const results = [];

for (const c of cases) {
  const key = makeWeakRSA(c.bits, c.kTarget, c.seed);
  const chamber = analyzeChamber(key.N, 53);

  // Run QNR-Fermat
  const t0 = performance.now();
  const qnr = qnrFermatAudit(key.N, c.kTarget * 4);
  const qnrMs = performance.now() - t0;

  if (!qnr.found || qnr.p * qnr.q !== key.N) {
    throw new Error(`QNR-Fermat failed on ${c.label}`);
  }

  // Verify Theorem 3.1 QNR Forbidden-Slope Law on the recovered slope m!
  const violations = chamber.bannedSlopePrimes.filter(r => qnr.slopeM % BigInt(r) === 0n);
  if (violations.length > 0) {
    throw new Error(`THEOREM 3.1 VIOLATION: banned primes ${violations} divided slopeM!`);
  }

  // Run exact Naive Fermat baseline (full run, zero extrapolation)
  const t1 = performance.now();
  const nv = naiveFermat(key.N, c.kTarget * 4);
  const naiveMs = performance.now() - t1;
  const naiveCalls = nv.isqrtCalls;
  const naiveScaled = false;
  if (!nv.found) throw new Error(`Naive Fermat failed on ${c.label}`);

  const speedup = naiveMs / qnrMs;
  const callReduction = naiveCalls / qnr.isqrtCalls;

  console.log(`[${c.label}]`);
  console.log(`  Modulus bits: ${chamber.bitLength} | Gap |q-p| ~ 2^${key.gapBits} | Steps scanned: ${qnr.stepsScanned.toLocaleString()}`);
  console.log(`  Theorem 3.1 Banned Slope Primes (<=53): {${chamber.bannedSlopePrimes.join(', ')}} (0 violations on slope m!)`);
  console.log(`  Naive Fermat : ${naiveMs.toFixed(1)} ms${naiveScaled ? ' (extrapolated from 50K steps)' : ''} | isqrt calls: ${naiveCalls.toLocaleString()}`);
  console.log(`  QNR-Fermat   : ${qnrMs.toFixed(1)} ms | isqrt calls: ${qnr.isqrtCalls.toLocaleString()} (${qnr.rejectionPct}% rejected)`);
  console.log(`  Speedup      : ${speedup.toFixed(1)}x faster | ${callReduction.toFixed(0)}x fewer BigInt isqrt calls\n`);

  results.push({
    label: c.label,
    modulusBits: chamber.bitLength,
    gapBits: key.gapBits,
    stepsScanned: qnr.stepsScanned,
    bannedSlopePrimesLe53: chamber.bannedSlopePrimes,
    theorem31Violations: violations.length,
    naiveMs: Number(naiveMs.toFixed(1)),
    naiveExtrapolated: naiveScaled,
    naiveIsqrtCalls: naiveCalls,
    qnrMs: Number(qnrMs.toFixed(1)),
    qnrIsqrtCalls: qnr.isqrtCalls,
    rejectionPct: qnr.rejectionPct,
    theoreticalRejectionPct: qnr.theoreticalRejectionPct,
    speedupX: Number(speedup.toFixed(1)),
    isqrtReductionX: Number(callReduction.toFixed(1))
  });
}

fs.writeFileSync(path.join(__dirname, 'results.json'), JSON.stringify({ generatedAt: new Date().toISOString(), results }, null, 2), 'utf8');
console.log('Saved verified results to results.json');
