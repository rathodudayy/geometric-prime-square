'use strict';

const { execFileSync } = require('child_process');
const path = require('path');

const scripts = [
  path.join(__dirname, 'systems', 'glog_zk', 'benchmark.js'),
  path.join(__dirname, 'systems', 'qnr_fermat', 'benchmark.js'),
  path.join(__dirname, 'systems', 'run_wave2_benchmarks.js')
];

console.log('Running complete GPS 7-System Applied CS Test & Benchmark Suite...\n');
for (const s of scripts) {
  execFileSync(process.execPath, [s], { stdio: 'inherit' });
  console.log('\n------------------------------------------------------------\n');
}
console.log('ALL 7 GPS APPLIED CS SYSTEMS PASSED 100%!');
