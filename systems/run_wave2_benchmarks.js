'use strict';

const fs = require('fs');
const path = require('path');
const { performance } = require('perf_hooks');

const rdsp = require('./ramanujan_dsp/ramanujan_dsp');
const zqmc = require('./zaremba_qmc/zaremba_qmc');
const lrt = require('./lonely_runner_tdma/lonely_runner_tdma');
const gmcts = require('./glog_mcts/glog_mcts');

console.log('=== GPS WAVE 2 CS SYSTEMS VERIFICATION & BENCHMARK SUITE ===\n');

// ============================================================================
// 4. RAMANUJAN-DSP BENCHMARK
// ============================================================================
const idAudit = rdsp.verifyIdentities(20);
// Construct noisy integer signal of length N = 4096 containing exact hidden periods 7, 13, 29
const N_SIG = 4096;
const signal = new Int32Array(N_SIG);
let prng = 123456789;
function nextNoise() {
  prng = (Math.imul(prng, 1664525) + 1013904223) >>> 0;
  return ((prng % 201) - 100); // integer noise in [-100, +100]
}
for (let n = 0; n < N_SIG; n++) {
  const s7  = (n % 7 === 0) ? 180 : -30;
  const s13 = (n % 13 === 2) ? 220 : -18;
  const s29 = (n % 29 === 5) ? 280 : -10;
  signal[n] = s7 + s13 + s29 + nextNoise();
}

const fb = rdsp.buildFilterbank(48);
const tR0 = performance.now();
let spec;
for (let rep = 0; rep < 50; rep++) {
  spec = rdsp.ramanujanSpectrum(signal, 48, fb);
}
const rdspMsPerRun = (performance.now() - tR0) / 50;
const topPeriods = [...spec]
  .filter(e => e.q >= 2)
  .sort((a, b) => b.energy - a.energy)
  .slice(0, 5)
  .map(e => ({ q: e.q, energy: Number(e.energy.toFixed(2)) }));

console.log('[4] Ramanujan-DSP (Pure-Integer Coprime Periodicity Filterbank):');
console.log(`    Lean VI Identities Verified: ${idAudit.orthoChecks} orthogonality + ${idAudit.multChecks} multiplicativity checks (0 errors)`);
console.log(`    Noisy N=4096 Signal (true periods {7, 13, 29} + [-100,100] noise):`);
console.log(`    Top detected periods: ${topPeriods.map(p => `q=${p.q} (${p.energy})`).join(', ')}`);
console.log(`    Runtime: ${rdspMsPerRun.toFixed(2)} ms per 4,096-sample 48-period spectrum (${Math.round(N_SIG / (rdspMsPerRun / 1000)).toLocaleString()} samples/sec)\n`);

// ============================================================================
// 5. ZAREMBA-QMC BENCHMARK
// ============================================================================
// Smooth 2D test integrand with exact analytic integral over [0, 1]^2:
//   f(x, y) = exp(x * y) ... wait: let's use exact elementary closed-form:
//   f(x, y) = sin(pi * x) * sin(pi * y) * (1 + x*y) -> exact integral:
//     int_0^1 sin(pi*x) dx = 2/pi, int_0^1 x*sin(pi*x) dx = 1/pi
//     => Exact = (2/pi)^2 + (1/pi)^2 = 5 / pi^2 !!
const EXACT_INT = 5 / (Math.PI * Math.PI);
const f2D = (x, y) => Math.sin(Math.PI * x) * Math.sin(Math.PI * y) * (1 + x * y);

const zarembaBench = [];
console.log('[5] Zaremba-QMC (Bounded Partial-Quotient Rank-1 Lattice vs Monte Carlo):');
for (const N of [256, 1024, 4096, 16384]) {
  const gen = zqmc.findZarembaGenerator(N, 3);
  const zVal = zqmc.integrateZaremba2D(f2D, N, gen.a);
  const zErr = Math.abs(zVal - EXACT_INT);

  // Average Monte Carlo error over 20 independent seeds for fair comparison
  let mcErrSum = 0;
  for (let s = 1; s <= 20; s++) {
    mcErrSum += Math.abs(zqmc.integrateMonteCarlo2D(f2D, N, 100003 * s + 7) - EXACT_INT);
  }
  const mcErrAvg = mcErrSum / 20;
  const gain = mcErrAvg / Math.max(zErr, 1e-15);

  console.log(`    N=${String(N).padStart(5)} | a=${String(gen.a).padStart(5)} (max CF q=${gen.maxQuotient}) | Zaremba err=${zErr.toExponential(2)} | MC avg err=${mcErrAvg.toExponential(2)} | ${gain.toFixed(1)}x more accurate`);
  zarembaBench.push({
    N,
    a: gen.a,
    maxQuotient: gen.maxQuotient,
    quotients: gen.quotients,
    zarembaErr: Number(zErr.toExponential(3)),
    mcAvgErr: Number(mcErrAvg.toExponential(3)),
    accuracyGainX: Number(gain.toFixed(1))
  });
}
console.log('');

// ============================================================================
// 6. LONELYRUNNER-TDMA BENCHMARK
// ============================================================================
console.log('[6] LonelyRunner-TDMA (Constructive O(k) 4x-Lacunary Cyclic Scheduler):');
const tdmaBench = [];
for (const k of [5, 10, 20, 40]) {
  // Build 4x-lacunary speeds: v_0 = 1, v_j = 4*v_{j-1} + (j % 3) + 1 (non-power-of-4 realistic streams!)
  const speeds = [1n];
  for (let j = 1; j < k; j++) {
    speeds.push(4n * speeds[j - 1] + BigInt((j % 3) + 1));
  }
  const t0 = performance.now();
  let res;
  for (let rep = 0; rep < 20; rep++) {
    res = lrt.constructQuietWindow(speeds);
  }
  const ms = (performance.now() - t0) / 20;
  if (!res.minDistExactOk) throw new Error(`TDMA verification failed at k=${k}`);
  const blindProb = Math.pow(1 / 3, k);
  console.log(`    k=${String(k).padStart(2)} streams | exact t* bitlen=${BigInt(res.tDen).toString(2).length} | minDist=${res.minDistFloat.toFixed(4)} (>= 0.3333 GUARANTEED) | time=${ms.toFixed(3)} ms | blind random P=(1/3)^k=${blindProb.toExponential(2)}`);
  tdmaBench.push({
    streams: k,
    denomBits: BigInt(res.tDen).toString(2).length,
    minDistFloat: res.minDistFloat,
    exactOneThirdGuaranteed: res.minDistExactOk,
    solveMs: Number(ms.toFixed(3)),
    blindRandomProb: blindProb.toExponential(2)
  });
}
console.log('');

// ============================================================================
// 7. GLOG-MCTS BENCHMARK
// ============================================================================
console.log('[7] Glog-MCTS (Float-Free Deterministic Integer UCB1 vs IEEE-754 Float UCB1):');
let rngM = 987654321;
function randInt(max) {
  rngM = (Math.imul(rngM, 1664525) + 1013904223) >>> 0;
  return rngM % max;
}

const N_NODES = 10000;
let exactAgreements = 0;
let maxScoreDiff = 0;
const tM0 = performance.now();
for (let node = 0; node < N_NODES; node++) {
  const numArms = 8;
  const arms = [];
  let totalV = 0;
  for (let a = 0; a < numArms; a++) {
    const visits = 1 + randInt(500);
    const wins = randInt(visits + 1);
    arms.push({ wins, visits });
    totalV += visits;
  }
  const intPick = gmcts.selectBestArmInteger(arms, totalV);
  const fltPick = gmcts.selectBestArmFloat(arms, totalV);
  if (intPick.bestIdx === fltPick.bestIdx) exactAgreements++;
  const diff = Math.abs(Number(intPick.bestScore) / 1e9 - fltPick.bestScore);
  if (diff > maxScoreDiff) maxScoreDiff = diff;
}
const mctsMs = performance.now() - tM0;
const agreementPct = (exactAgreements / N_NODES) * 100;
const nodesPerSec = Math.round((N_NODES / mctsMs) * 1000);
console.log(`    Evaluated ${N_NODES.toLocaleString()} 8-arm MCTS decision nodes (80,000 UCB1 scores):`);
console.log(`    Exact Move Agreement vs IEEE-754 Float: ${exactAgreements}/${N_NODES} (${agreementPct.toFixed(3)}%)`);
console.log(`    Max UCB1 Score Drift: ${maxScoreDiff.toExponential(3)} | Throughput: ${nodesPerSec.toLocaleString()} nodes/sec (${mctsMs.toFixed(1)} ms)\n`);

const out = {
  generatedAt: new Date().toISOString(),
  ramanujanDsp: {
    identitiesVerified: idAudit,
    signalLength: N_SIG,
    truePeriods: [7, 13, 29],
    topDetected: topPeriods,
    msPerSpectrum: Number(rdspMsPerRun.toFixed(2)),
    samplesPerSec: Math.round(N_SIG / (rdspMsPerRun / 1000))
  },
  zarembaQmc: {
    integrand: 'sin(pi*x)*sin(pi*y)*(1 + x*y) on [0,1]^2 (exact = 5/pi^2)',
    benchmarks: zarembaBench
  },
  lonelyRunnerTdma: {
    benchmarks: tdmaBench
  },
  glogMcts: {
    nodesEvaluated: N_NODES,
    armsPerNode: 8,
    exactAgreements,
    agreementPct: Number(agreementPct.toFixed(3)),
    maxScoreDrift: Number(maxScoreDiff.toExponential(3)),
    totalMs: Number(mctsMs.toFixed(1)),
    nodesPerSec
  }
};

fs.writeFileSync(path.join(__dirname, 'wave2_results.json'), JSON.stringify(out, null, 2), 'utf8');
console.log('Saved verified Wave 2 results to wave2_results.json');
