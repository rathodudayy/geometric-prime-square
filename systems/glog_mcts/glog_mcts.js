'use strict';

/**
 * Glog-MCTS: Float-Free Deterministic Integer UCB1 Engine
 * Connects GPS Paper I-II (Glog_ZK + Exact isqrt) directly back to Monte Carlo Tree Search
 * (chess bots, AlphaZero-style search, multi-armed bandits, embedded/WASM/ZK game trees).
 *
 * Standard UCB1 formula (float):
 *   UCB1(i) = (wins_i / visits_i) + c * sqrt(ln(N) / visits_i)
 *
 * Deterministic Integer GPS-UCB1 formula (1e9 fixed-point scale, ZERO floats!):
 *   1. Exploit term: floor(wins_i * 1e9 / visits_i)
 *   2. Log term:     lnN_Wad = glogZK_Wad(N, 64)  (1e18 WAD pure-rational BigInt!)
 *   3. Explore term: floor(c_1e9 * isqrt(lnN_Wad / visits_i) / 1e9)
 *      Note: sqrt(lnN_Wad / visits_i) = sqrt(ln(N) / visits_i) * 1e9  AUTOMATICALLY!
 *      Because WAD = 1e18 = (1e9)^2, taking integer isqrt(lnN_Wad / visits_i) produces
 *      EXACT 1e9 fixed-point precision in ONE integer square root!
 *
 * Result:
 *   - 100% bit-identical across x86, ARM, WASM, Solidity, and FPGA
 *   - Zero Math.log, zero Math.sqrt, zero IEEE-754 floating point!
 */

const { glogZK_Wad, isqrtBigInt } = require('../glog_zk/glog_zk');

const SCALE9 = 1000000000n; // 1e9 fixed-point score scale
const DEFAULT_C_SCALE9 = 1414213562n; // round(sqrt(2) * 1e9)

/**
 * Compute pure-integer UCB1 score (scaled by 1e9) with zero floating-point operations.
 */
function ucb1IntegerScore(wins, visits, parentVisits, cScale9 = DEFAULT_C_SCALE9) {
  const w = BigInt(wins);
  const n = BigInt(visits);
  const N = BigInt(parentVisits);
  if (n === 0n) return 10n ** 30n; // unvisited priority (+infinity)
  const exploit = (w * SCALE9) / n;
  if (N <= 1n) return exploit;
  const lnNWad = glogZK_Wad(N, 64); // 1e18 WAD
  const inside = lnNWad / n;        // (ln(N) / n) * 1e18
  const sqrtTerm = isqrtBigInt(inside); // sqrt(ln(N) / n) * 1e9 !!
  const explore = (cScale9 * sqrtTerm) / SCALE9;
  return exploit + explore;
}

/**
 * Standard IEEE-754 floating-point UCB1 reference.
 */
function ucb1FloatScore(wins, visits, parentVisits, c = Math.SQRT2) {
  if (visits === 0) return Infinity;
  return (wins / visits) + c * Math.sqrt(Math.log(Math.max(1, parentVisits)) / visits);
}

/**
 * Select best child arm using pure-integer GPS-UCB1.
 */
function selectBestArmInteger(arms, parentVisits, cScale9 = DEFAULT_C_SCALE9) {
  let bestIdx = 0;
  let bestScore = -1n;
  for (let i = 0; i < arms.length; i++) {
    const sc = ucb1IntegerScore(arms[i].wins, arms[i].visits, parentVisits, cScale9);
    if (sc > bestScore) {
      bestScore = sc;
      bestIdx = i;
    }
  }
  return { bestIdx, bestScore };
}

/**
 * Select best child arm using IEEE-754 float UCB1.
 */
function selectBestArmFloat(arms, parentVisits, c = Math.SQRT2) {
  let bestIdx = 0;
  let bestScore = -Infinity;
  for (let i = 0; i < arms.length; i++) {
    const sc = ucb1FloatScore(arms[i].wins, arms[i].visits, parentVisits, c);
    if (sc > bestScore) {
      bestScore = sc;
      bestIdx = i;
    }
  }
  return { bestIdx, bestScore };
}

module.exports = {
  SCALE9,
  DEFAULT_C_SCALE9,
  ucb1IntegerScore,
  ucb1FloatScore,
  selectBestArmInteger,
  selectBestArmFloat
};
