'use strict';

/**
 * ZeroDep-NT Automated Submission Verifier
 * Audits any candidate Init-only Lean 4.36.0 proof file for:
 *   1. Strict trust-boundary compliance (0 sorry, 0 admit, 0 axiom, 0 Classical, 0 native_decide, 0 external import)
 *   2. Exact kernel compilation against leanprover/lean4:v4.36.0
 *
 * Usage: node verify_submission.js <path-to-file.lean>
 */

const fs = require('fs');
const { execFileSync } = require('child_process');
const { performance } = require('perf_hooks');

const LEAN_BIN = process.env.LEAN_BIN || 'C:\\Users\\ratho\\.elan\\toolchains\\leanprover--lean4---v4.36.0\\bin\\lean.exe';

function verifyLeanSubmission(filePath) {
  const raw = fs.readFileSync(filePath, 'utf8');
  const noBlock = raw.replace(/\/-[\s\S]*?-\//g, m => m.replace(/[^\n]/g, ' '));
  const clean = noBlock.split('\n').map(ln => ln.replace(/--.*/, '')).join('\n');

  const rules = [
    ['sorry', /\bsorry\b/],
    ['admit', /\badmit\b/],
    ['axiom', /^\s*axiom\b/m],
    ['Classical', /\bClassical\b/],
    ['native_decide', /\bnative_decide\b/],
    ['unsafe', /\bunsafe\b/],
    ['implemented_by', /\bimplemented_by\b/],
    ['extern', /\bextern\b/],
    ['import', /^\s*import\b/m],
    ['noncomputable', /\bnoncomputable\b/]
  ];

  const violations = [];
  for (const [name, re] of rules) {
    if (re.test(clean)) violations.push(name);
  }
  if (violations.length > 0) {
    return { passed: false, stage: 'trust-boundary', violations };
  }

  const t0 = performance.now();
  try {
    execFileSync(LEAN_BIN, [filePath], { stdio: 'pipe', timeout: 120000 });
    return { passed: true, compileMs: Number((performance.now() - t0).toFixed(1)), violations: [] };
  } catch (err) {
    return {
      passed: false,
      stage: 'lean-kernel',
      compileMs: Number((performance.now() - t0).toFixed(1)),
      diagnostics: (err.stdout ? err.stdout.toString('utf8') : '') + (err.stderr ? err.stderr.toString('utf8') : '')
    };
  }
}

if (require.main === module) {
  const target = process.argv[2];
  if (!target) {
    console.error('Usage: node verify_submission.js <file.lean>');
    process.exit(1);
  }
  const res = verifyLeanSubmission(target);
  console.log(JSON.stringify(res, null, 2));
  process.exit(res.passed ? 0 : 1);
}

module.exports = { verifyLeanSubmission };
