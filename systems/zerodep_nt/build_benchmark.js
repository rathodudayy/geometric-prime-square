'use strict';

/**
 * ZeroDep-NT Benchmark Builder & Trust-Boundary Verifier
 * Extracts a curated 50-problem Init-only Lean 4.36.0 autoformalization & theorem-proving
 * benchmark directly from the 6 standalone GPS Lean 4 modules (888 public theorems, 0 sorry),
 * and runs real Lean 4.36.0 compilation benchmarks on ZeroDepNT_Core.lean + all 6 GPS files.
 */

const fs = require('fs');
const path = require('path');
const { execFileSync } = require('child_process');
const { performance } = require('perf_hooks');

const LEAN_BIN = 'C:\\Users\\ratho\\.elan\\toolchains\\leanprover--lean4---v4.36.0\\bin\\lean.exe';
const WORKSPACE = 'g:/My Codes/MyLLM';
const OUT_DIR = __dirname;

const MODULES = [
  { part: 'Part I',   tier: 'Tier 1: Chamber & Sieve Foundations', file: 'GPS_Lean_Part_I_Chambers_Sieves.lean' },
  { part: 'Part II',  tier: 'Tier 2: Dipoles, Rational Log & Classicals', file: 'GPS_Lean_Part_II_Dipoles_Riemann.lean' },
  { part: 'Part III', tier: 'Tier 2: Dynamics & Diophantine Shells', file: 'GPS_Lean_Part_III_Dynamics_Diophantine.lean' },
  { part: 'Part IV',  tier: 'Tier 3: Modular & CongMod Obstructions', file: 'GPS_Lean_Part_IV_Bricks_Ramanujan_CongMod.lean' },
  { part: 'Part V',   tier: 'Tier 3: Rotors, Spheres & Spectral Codes', file: 'GPS_Lean_Part_V_Rotors_Spheres_Spectra.lean' },
  { part: 'Part VI',  tier: 'Tier 4: Gnomon Chains & Lattice Phase Atlas', file: 'GPS_Lean_Part_VI_Gnomon_Conjectures_Phases.lean' }
];

function stripComments(src) {
  const noBlock = src.replace(/\/-[\s\S]*?-\//g, m => m.replace(/[^\n]/g, ' '));
  return noBlock.split('\n').map(ln => ln.replace(/--.*/, '')).join('\n');
}

function extractPublicTheorems(filePath) {
  const raw = fs.readFileSync(filePath, 'utf8');
  const clean = stripComments(raw);
  const lines = raw.split('\n');
  const thms = [];

  // Match top-level `theorem name ... := by` or `theorem name ... :=`
  const re = /^theorem\s+([A-Za-z0-9_']+)([\s\S]*?):=/gm;
  let m;
  while ((m = re.exec(clean)) !== null) {
    const name = m[1];
    const sig = m[2].replace(/\s+/g, ' ').trim();
    const lineNum = clean.slice(0, m.index).split('\n').length;
    // Skip overly trivial single-number decide checks for benchmark curation
    const isUniversal = /\([^)]*:\s*(Nat|Int|List|Bool|Fin|Rat)/.test(sig) || /∀/.test(sig);
    thms.push({ name, sig, lineNum, isUniversal });
  }
  return { totalLines: lines.length, thms, raw, clean };
}

function auditTrustBoundary(clean) {
  const checks = [
    ['sorry', /\bsorry\b/],
    ['admit', /\badmit\b/],
    ['axiom', /^\s*axiom\b/m],
    ['Classical', /\bClassical\b/],
    ['native_decide', /\bnative_decide\b/],
    ['unsafe', /\bunsafe\b/],
    ['import', /^\s*import\b/m],
    ['noncomputable', /\bnoncomputable\b/]
  ];
  const flags = [];
  for (const [label, re] of checks) {
    if (re.test(clean)) flags.push(label);
  }
  return flags;
}

function compileLean(filePath) {
  const t0 = performance.now();
  execFileSync(LEAN_BIN, [filePath], { stdio: 'pipe', timeout: 120000 });
  const ms = performance.now() - t0;
  return Number(ms.toFixed(1));
}

console.log('=== ZERODEP-NT LEAN 4.36.0 COMPILATION & BENCHMARK BUILD ===\n');

// 1. Compile and audit ZeroDepNT_Core.lean
const corePath = path.join(OUT_DIR, 'ZeroDepNT_Core.lean');
const coreParsed = extractPublicTheorems(corePath);
const coreFlags = auditTrustBoundary(coreParsed.clean);
if (coreFlags.length > 0) throw new Error(`Core trust-boundary violation: ${coreFlags}`);
const coreCompileMs = compileLean(corePath);
console.log(`[1] Compiled ZeroDepNT_Core.lean with Lean 4.36.0:`);
console.log(`    Lines: ${coreParsed.totalLines} | Public Theorems: ${coreParsed.thms.length} | Cold Compile: ${coreCompileMs} ms | Trust Flags: NONE\n`);

// 2. Extract curated 50-problem tiered benchmark across all 6 GPS Lean modules
// Pick evenly distributed universal theorems from each module (8 from Parts I-V, 10 from Part VI = 50 total)
const quotas = [8, 8, 8, 8, 8, 10];
const problems = [];
const moduleStats = [];

console.log('[2] Extracting 50 universal Init-only benchmark tasks & benchmarking Lean 4.36.0 compilation:');
for (let idx = 0; idx < MODULES.length; idx++) {
  const mod = MODULES[idx];
  const fullPath = path.join(WORKSPACE, mod.file);
  const parsed = extractPublicTheorems(fullPath);
  const flags = auditTrustBoundary(parsed.clean);
  if (flags.length > 0) throw new Error(`${mod.file} trust-boundary violation: ${flags}`);

  // Measure actual cold compile time with lean.exe!
  const compileMs = compileLean(fullPath);
  const univ = parsed.thms.filter(t => t.isUniversal && t.sig.length >= 25 && t.sig.length <= 280);
  const q = quotas[idx];
  const stride = Math.max(1, Math.floor(univ.length / q));

  const picked = [];
  for (let i = 0; i < univ.length && picked.length < q; i += stride) {
    picked.push(univ[i]);
  }
  // Fill any remaining if stride skipped end
  for (let i = 0; i < univ.length && picked.length < q; i++) {
    if (!picked.includes(univ[i])) picked.push(univ[i]);
  }

  for (const t of picked) {
    problems.push({
      id: `ZDNT-${String(problems.length + 1).padStart(2, '0')}`,
      tier: mod.tier,
      sourceModule: mod.part,
      sourceFile: mod.file,
      line: t.lineNum,
      theoremName: t.name,
      statement: `theorem ${t.name} ${t.sig} := by sorry`,
      rules: 'Init-only Lean 4.36.0: zero imports, zero sorry, zero Classical, zero native_decide.'
    });
  }

  moduleStats.push({
    part: mod.part,
    file: mod.file,
    lines: parsed.totalLines,
    publicTheorems: parsed.thms.length,
    universalTheorems: univ.length,
    pickedForBenchmark: picked.length,
    coldCompileMs: compileMs,
    trustBoundary: 'CLEAN (0 sorry, 0 axiom, 0 import)'
  });

  console.log(`    ${mod.part.padEnd(8)} | ${String(parsed.totalLines).padStart(5)} lines | ${String(parsed.thms.length).padStart(3)} pub thms | compile: ${String(compileMs).padStart(7)} ms | picked: ${picked.length}`);
}

const totalCompileMs = moduleStats.reduce((a, b) => a + b.coldCompileMs, 0);
const totalPubThms = moduleStats.reduce((a, b) => a + b.publicTheorems, 0);
const totalLines = moduleStats.reduce((a, b) => a + b.lines, 0);

const benchmarkArtifact = {
  name: 'ZeroDep-NT',
  version: '1.0.0',
  leanVersion: 'leanprover/lean4:v4.36.0',
  generatedAt: new Date().toISOString(),
  summary: {
    coreKernelFile: 'ZeroDepNT_Core.lean',
    coreKernelLines: coreParsed.totalLines,
    coreKernelTheorems: coreParsed.thms.length,
    coreKernelCompileMs: coreCompileMs,
    archiveModules: 6,
    archiveTotalLines: totalLines,
    archivePublicTheorems: totalPubThms,
    archiveTotalColdCompileMs: Number(totalCompileMs.toFixed(1)),
    benchmarkProblemCount: problems.length,
    trustBoundary: '0 sorry, 0 axiom, 0 Classical, 0 native_decide, 0 external imports'
  },
  moduleStats,
  problems
};

fs.writeFileSync(path.join(OUT_DIR, 'zerodep_nt_benchmark_50.json'), JSON.stringify(benchmarkArtifact, null, 2), 'utf8');
console.log(`\n[3] Saved ${problems.length}-problem benchmark suite to zerodep_nt_benchmark_50.json`);
console.log(`    Total cold compile across ALL 6 GPS modules (${totalLines.toLocaleString()} lines, ${totalPubThms} theorems): ${(totalCompileMs / 1000).toFixed(2)}s!`);
