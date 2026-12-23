// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/**
 * @title GlogZK
 * @author Udaybhansinh Rathod (ORCID: 0009-0005-5042-4586)
 * @notice Pure-rational, float-free 1e18-WAD natural logarithm and Shannon entropy
 *         derived from the Geometric Prime Square (GPS) Quadratic Chamber Framework.
 *
 *         Every positive integer x >= 1 is bit-normalized by an even shift 4^k into
 *         the 16-chamber band u in [256, 1024), where S = isqrt(u) in [16..31], and
 *         evaluated via a single exact rational Pade-[1/1] chamber residual:
 *
 *           ln(x) ~= 2*ln(S) + 2*(u - S^2)/(u + S^2) + k * ln(4).
 *
 *         Properties:
 *           - O(1) execution time and gas for any uint256 x >= 1
 *           - Zero floating-point arithmetic, zero iterative log loops
 *           - 16 exact precomputed integer anchors (max relative error < 0.0036% on [256, 1024))
 *           - Deterministic on-chain Shannon entropy H_GPS(weights) in nats (1e18 WAD)
 */
library GlogZK {
    uint256 internal constant WAD = 1e18;
    uint256 internal constant LN4_WAD = 1386294361119890619; // round(2 * ln(2) * 1e18)

    error ZeroInput();

    /// @notice Exact floor integer square root (Babylonian / Newton iteration).
    function isqrt(uint256 x) internal pure returns (uint256 r) {
        if (x == 0) return 0;
        uint256 xAux = x;
        r = 1;
        if (xAux >= 0x100000000000000000000000000000000) { xAux >>= 128; r <<= 64; }
        if (xAux >= 0x10000000000000000) { xAux >>= 64; r <<= 32; }
        if (xAux >= 0x100000000) { xAux >>= 32; r <<= 16; }
        if (xAux >= 0x10000) { xAux >>= 16; r <<= 8; }
        if (xAux >= 0x100) { xAux >>= 8; r <<= 4; }
        if (xAux >= 0x10) { xAux >>= 4; r <<= 2; }
        if (xAux >= 0x4) { r <<= 1; }
        unchecked {
            r = (r + x / r) >> 1;
            r = (r + x / r) >> 1;
            r = (r + x / r) >> 1;
            r = (r + x / r) >> 1;
            r = (r + x / r) >> 1;
            r = (r + x / r) >> 1;
            r = (r + x / r) >> 1;
            uint256 r1 = x / r;
            return r < r1 ? r : r1;
        }
    }

    /// @notice Exact precomputed chamber wall anchors round(2 * ln(S) * 1e18) for S in [16..31].
    function chamberAnchor16(uint256 S) internal pure returns (uint256) {
        if (S == 16) return 5545177444479562475;
        if (S == 17) return 5666426688112432160;
        if (S == 18) return 5780743515792329384;
        if (S == 19) return 5888877958332880920;
        if (S == 20) return 5991464547107981987;
        if (S == 21) return 6089044875446845993;
        if (S == 22) return 6182084906716631707;
        if (S == 23) return 6270988431858299382;
        if (S == 24) return 6356107660695891239;
        if (S == 25) return 6437751649736401498;
        if (S == 26) return 6516193076042964091;
        if (S == 27) return 6591673732008658148;
        if (S == 28) return 6664409020350407848;
        if (S == 29) return 6734591659972948054;
        if (S == 30) return 6802394763324310751;
        return 6867974408970292492; // S == 31
    }

    /// @notice O(1) pure-rational natural logarithm ln(x) scaled by 1e18 (WAD) for uint256 x >= 1.
    ///         Safe from overflow up to x < 2^192 (uses exact bit-pair normalization).
    function glogWad(uint256 x) internal pure returns (uint256) {
        if (x == 0) revert ZeroInput();
        if (x == 1) return 0;

        // Find highest bit position msb (0..255)
        uint256 t = x;
        uint256 msb = 0;
        if (t >= 1 << 128) { t >>= 128; msb += 128; }
        if (t >= 1 << 64)  { t >>= 64;  msb += 64;  }
        if (t >= 1 << 32)  { t >>= 32;  msb += 32;  }
        if (t >= 1 << 16)  { t >>= 16;  msb += 16;  }
        if (t >= 1 << 8)   { t >>= 8;   msb += 8;   }
        if (t >= 1 << 4)   { t >>= 4;   msb += 4;   }
        if (t >= 1 << 2)   { t >>= 2;   msb += 2;   }
        if (t >= 1 << 1)   { msb += 1; }

        // Normalize x into 64-bit scaled window U in [256 * 2^50, 1024 * 2^50)
        // preserving 50 fractional bits of precision while staying well within uint256.
        int256 pairShift = (int256(msb) - 8) / 2;
        if (int256(msb) < 8 && (int256(msb) - 8) % 2 != 0) {
            pairShift -= 1;
        }

        uint256 uScaled;
        uint256 scaleBit = 50;
        uint256 scale = 1 << scaleBit;

        if (pairShift >= 0) {
            uint256 shift = uint256(pairShift) * 2;
            if (shift <= scaleBit) {
                uScaled = x << (scaleBit - shift);
            } else {
                uScaled = x >> (shift - scaleBit);
            }
        } else {
            uint256 upShift = uint256(-pairShift) * 2;
            uScaled = x << (scaleBit + upShift);
        }

        // Guarantee uInt = uScaled >> 50 lies in [256, 1024)
        while (uScaled < (256 << scaleBit)) {
            uScaled <<= 2;
            pairShift -= 1;
        }
        while (uScaled >= (1024 << scaleBit)) {
            uScaled >>= 2;
            pairShift += 1;
        }

        uint256 uInt = uScaled >> scaleBit;
        uint256 S = isqrt(uInt);
        uint256 s2Scaled = (S * S) << scaleBit;

        // Exact Pade-[1/1] chamber residual: 2 * (u - S^2) / (u + S^2) * WAD
        uint256 num = (uScaled - s2Scaled) * 2;
        uint256 den = uScaled + s2Scaled;
        uint256 padeWad = (num * WAD + (den >> 1)) / den;

        int256 res = int256(chamberAnchor16(S)) + int256(padeWad) + pairShift * int256(LN4_WAD);
        return res > 0 ? uint256(res) : 0;
    }

    /// @notice Deterministic on-chain Shannon entropy H_GPS(weights) in nats (1e18 WAD).
    function entropyWad(uint256[] memory weights) internal pure returns (uint256) {
        uint256 total = 0;
        uint256 len = weights.length;
        for (uint256 i = 0; i < len; ++i) {
            total += weights[i];
        }
        if (total == 0) return 0;

        uint256 lnTotal = glogWad(total);
        uint256 weightedSum = 0;
        for (uint256 i = 0; i < len; ++i) {
            uint256 w = weights[i];
            if (w > 1) {
                weightedSum += w * glogWad(w);
            }
        }
        uint256 avgLn = (weightedSum + (total >> 1)) / total;
        return lnTotal > avgLn ? lnTotal - avgLn : 0;
    }
}
