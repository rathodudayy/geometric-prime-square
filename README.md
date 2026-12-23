# Geometric Prime Square (GPS) Framework & Applied CS Suite

[![Paper I DOI](https://img.shields.io/badge/Paper%20I-10.5281%2Fzenodo.25553144-d4af37)](https://doi.org/10.5281/zenodo.25553144)
[![Paper II DOI](https://img.shields.io/badge/Paper%20II-10.5281%2Fzenodo.25553326-d4af37)](https://doi.org/10.5281/zenodo.25553326)
[![Paper III DOI](https://img.shields.io/badge/Paper%20III-10.5281%2Fzenodo.25556585-d4af37)](https://doi.org/10.5281/zenodo.25556585)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-905%20Public%20Theorems%20(0%20sorry)-10b981)](#lean-4-archive)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Udaybhansinh Rathod ([ORCID: 0009-0005-5042-4586](https://orcid.org/0009-0005-5042-4586))  
**Live Research Hub & Browser Labs:** [udayrathod.com/math](https://udayrathod.com/math) · [udayrathod.com/gps](https://udayrathod.com/gps) · [udayrathod.com/gps-lab](https://udayrathod.com/gps-lab)

---

## Overview

The **Geometric Prime Square (GPS) Framework** partitions the positive integers into disjoint quadratic chambers $C_S = [S^2, (S+1)^2)$ of gnomon width $W(S) = 2S + 1$ and pronic midpoint wall $W_0 = S(S + 1)$. This repository contains:

1. **The Completed 3-Volume Monograph Trilogy** (`papers/`, 48 pages total, all DOIs minted on Zenodo).
2. **Standalone `Init`-Only Lean 4.36.0 Archive** (`lean/`, **6 trilogy modules + `ZeroDepNT_Core.lean`**, **21,972 lines**, **905 public / +185 private theorems**, **0 `sorry`**, **0 custom axioms**, **0 `Classical`**, **0 Mathlib dependencies**).
3. **Seven Live, Zero-Dependency Applied Computer Science Systems** (`systems/`), turning proved GPS theorems into practical software for ZK circuits, weak RSA auditing, Lean 4 AI benchmarking, integer signal processing, Quasi-Monte Carlo integration, deterministic cyclic scheduling, and float-free MCTS game tree search.

---

## Seven Applied Computer Science Systems (`systems/`)

| # | System | Mathematical Basis (GPS) | Measured Verification & Benchmark | Key Files |
|---|---|---|---|---|
| 1 | **`Glog-ZK`** | Quadratic-chamber Padé-`[1/1]` pure-rational log + `H_GPS` entropy | **50 BN254 R1CS constraints** (`768/768` verified, `0.0024%` max rel err); `0.000076%` rel err (64 anchors); `1.20M` BigInt ops/sec; bit-identical JS / Solidity / Circom | `systems/glog_zk/` (`glog_zk.js`, `GlogZK.sol`, `glog_zk.circom`) |
| 2 | **`QNR-Fermat`** | Paper III Thm. 3.1 QNR forbidden-slope law (`Delta = 1 - 4d`) + multi-wheel QR bitmasks | **3,778x faster** than naive Fermat on a 500K-step weak RSA-2048 modulus (`0.9 ms` vs `3,375.7 ms`, `99.992%` rejected, `40` vs `500,000` `isqrt` calls, `0` Thm. 3.1 violations) | `systems/qnr_fermat/` (`qnr_fermat.js`, `benchmark.js`) |
| 3 | **`ZeroDep-NT`** | Bare `Init`-only Lean 4.36.0 kernel & 50 universal theorem tasks | `ZeroDepNT_Core.lean` (`341` lines, `17` thms) cold-compiles in **1.55s**; all 6 GPS modules (`21,631` lines, `888` thms) cold-compile in **70.77s** (`0 sorry`, `0 import`) | `systems/zerodep_nt/` (`ZeroDepNT_Core.lean`, `zerodep_nt_benchmark_50.json`, `verify_submission.js`) |
| 4 | **`Ramanujan-DSP`** | Lean Part VI coprime Ramanujan-sum orthogonality (`c_q(n) in Z`) | `210` orthogonality + `1,536` multiplicativity checks (`0` errors); recovers buried periods `{7, 13, 29}` under heavy noise at **3.85M samples/sec** (`1.06 ms`, zero `sin/cos`) | `systems/ramanujan_dsp/ramanujan_dsp.js` |
| 5 | **`Zaremba-QMC`** | Lean Part V bounded partial-quotient continued fractions (`max CF <= 3`) | Optimal dyadic generators up to `N = 16,384`: **363x** (`N=256`) to **93,679x** (`N=16,384`) lower 2D integration error than Monte Carlo at equal `N` | `systems/zaremba_qmc/zaremba_qmc.js` |
| 6 | **`LonelyRunner-TDMA`** | Lean Part V constructive `4x`-lacunary `[1/3, 2/3]` nested interval pinning | Solves `k = 40` periodic streams (blind random probability `8.23e-20`) in **0.059 ms** with exact rational separation `>= 0.4259 >= 1/3` | `systems/lonely_runner_tdma/lonely_runner_tdma.js` |
| 7 | **`Glog-MCTS`** | `Glog-ZK-64` + exact `isqrt` deterministic `1e9` integer UCB1 | **10,000 / 10,000 (100.000%)** exact move agreement vs IEEE-754 float UCB1 across 80,000 scores (`max drift 4.94e-7`, **110,039 nodes/sec**, zero floats) | `systems/glog_mcts/glog_mcts.js` |

---

## Quick Start (Zero External Dependencies)

Requires only **Node.js 18+** (and optionally **Lean `v4.36.0`** to re-compile the `.lean` modules):

```bash
# Run all 7 CS system verification suites & benchmarks
npm test

# Verify the ZeroDep-NT Lean 4.36.0 micro-kernel (requires lean v4.36.0)
lean lean/ZeroDepNT_Core.lean

# Audit any standalone Init-only Lean 4 submission
node systems/zerodep_nt/verify_submission.js lean/ZeroDepNT_Core.lean
```

---

## Lean 4 Archive (`lean/`)

Every file compiles directly against bare `leanprover/lean4:v4.36.0` with **zero imports**, **zero `sorry`**, **zero custom axioms**, and **zero `Classical`**:

| Module | File | Lines | Public (+Priv) Thms | Cold Compile (v4.36.0) |
|---|---|---:|---:|---:|
| Core Kernel | `ZeroDepNT_Core.lean` | 341 | 17 | 1.55 s |
| Part I | `GPS_Lean_Part_I_Chambers_Sieves.lean` | 3,096 | 105 (+9) | 12.93 s |
| Part II | `GPS_Lean_Part_II_Dipoles_Riemann.lean` | 2,274 | 136 (+1) | 5.83 s |
| Part III | `GPS_Lean_Part_III_Dynamics_Diophantine.lean` | 1,568 | 92 (+10) | 4.43 s |
| Part IV | `GPS_Lean_Part_IV_Bricks_Ramanujan_CongMod.lean` | 8,157 | 253 (+108) | 33.62 s |
| Part V | `GPS_Lean_Part_V_Rotors_Spheres_Spectra.lean` | 2,202 | 75 (+45) | 5.16 s |
| Part VI | `GPS_Lean_Part_VI_Gnomon_Conjectures_Phases.lean` | 4,334 | 227 (+12) | 8.80 s |
| **TOTAL** | **7 Standalone `Init`-Only Modules** | **21,972** | **905 (+185)** | **72.32 s** |

---

## Epistemic Boundaries

Every claim in this repository follows a strict three-tier separation:
- **Tier A (Machine-Verified Core):** All `905` public Lean 4.36.0 theorems (`0 sorry`, `0` custom axioms).
- **Tier B (Analytic & Audited Benchmarks):** Unconditional analytic bounds, deterministic audits up to $X = 10^{13}$ and $S = 10^9$, and reproducible CS benchmarks in `systems/`.
- **Tier C (Open Barriers, Explicitly Quarantined):** The Riemann Hypothesis, pointwise Oppermann's conjecture across the $X^{0.525} \to X^{0.500}$ Type II parity wall, global Collatz, Goldbach, ABC, and general random 2048-bit RSA factoring remain **open** and are never claimed solved (`QNR-Fermat` specifically audits *weak / close-prime* RSA keys).

---

## Citation (BibTeX)

```bibtex
@misc{rathod2026gps1,
  author = {Udaybhansinh Rathod},
  title  = {The Geometric Prime Square Framework (Paper I): Unified Architecture, Quadratic Chamber Dynamics, Spectral Duality, and Obstructions},
  year   = {2026},
  doi    = {10.5281/zenodo.25553144}
}

@misc{rathod2026gps2,
  author = {Udaybhansinh Rathod},
  title  = {The Geometric Prime Square Framework (Paper II): Complete Step-by-Step Proofs, Elementary Derivations, and Standalone Lean 4 Archive},
  year   = {2026},
  doi    = {10.5281/zenodo.25553326}
}

@misc{rathod2026gps3,
  author = {Udaybhansinh Rathod},
  title  = {The Geometric Prime Square Framework (Paper III): Gnomon Domino Chains, the Pronic Zeta Counterexample, Extended Chamber Conjectures, and the Discrete Phase Atlas},
  year   = {2026},
  doi    = {10.5281/zenodo.25556585}
}
```
