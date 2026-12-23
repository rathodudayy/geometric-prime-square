pragma circom 2.1.6;

/*
 * GlogZK Chamber Pade-[1/1] Logarithm Template (Circom 2.1)
 * Author: Udaybhansinh Rathod (ORCID: 0009-0005-5042-4586)
 *
 * Verifies pure-rational natural logarithm ln(u) in 1e18 WAD fixed-point for
 * any normalized integer chamber input u in [256, 1024) using ONLY:
 *   - 1 quadratic chamber root verification: S^2 <= u < (S + 1)^2
 *   - 1 bilinear 16-entry anchor lookup (5 non-linear multiplications + 4 bits)
 *   - 1 single-division Pade-[1/1] chamber residual check: q * (u + S^2) + e = 2 * WAD * (u - S^2)
 *
 * Total verified R1CS cost: 50 constraints (compared to 350-900+ for polynomial log circuits).
 */

template Num2BitsStrict(n) {
    signal input in;
    signal output out[n];
    var lc = 0;
    var e2 = 1;
    for (var i = 0; i < n; i++) {
        out[i] <-- (in >> i) & 1;
        out[i] * (1 - out[i]) === 0;
        lc += out[i] * e2;
        e2 = e2 + e2;
    }
    lc === in;
}

template GlogZKChamber16() {
    signal input u;       // Normalized integer in [256, 1024)
    signal output lnWad;  // Pure-rational ln(u) * 1e18 (max rel error < 0.0036%)

    var WAD = 1000000000000000000;

    // 16 exact precomputed chamber wall anchors round(2 * ln(S) * 1e18), S = 16..31
    var ANCHOR[16] = [
        5545177444479562475, 5666426688112432160, 5780743515792329384, 5888877958332880920,
        5991464547107981987, 6089044875446845993, 6182084906716631707, 6270988431858299382,
        6356107660695891239, 6437751649736401498, 6516193076042964091, 6591673732008658148,
        6664409020350407848, 6734591659972948054, 6802394763324310751, 6867974408970292492
    ];

    // 1. Witness chamber side S = isqrt(u) in [16..31]
    signal S;
    S <-- isqrt_witness(u);

    signal S_sq;
    S_sq <== S * S;

    // Verify S^2 <= u <= S^2 + 2S  (i.e. rem in [0, 63] and 2S - rem in [0, 63])
    signal rem;
    rem <== u - S_sq;
    component remRange = Num2BitsStrict(6);
    remRange.in <== rem;

    component gapRange = Num2BitsStrict(6);
    gapRange.in <== 2 * S - rem;

    // 2. Bilinear 4x4 Lookup on idx = S - 16 in [0..15] (only 5 non-linear gates!)
    component idxBits = Num2BitsStrict(4);
    idxBits.in <== S - 16;

    signal p01 <== idxBits.out[0] * idxBits.out[1];
    signal p23 <== idxBits.out[2] * idxBits.out[3];

    var L[4];
    for (var i = 0; i < 4; i++) {
        var a0 = ANCHOR[i];
        var a1 = ANCHOR[i + 4];
        var a2 = ANCHOR[i + 8];
        var a3 = ANCHOR[i + 12];
        L[i] = a0 + (a1 - a0) * idxBits.out[2] + (a2 - a0) * idxBits.out[3] + (a0 - a1 - a2 + a3) * p23;
    }

    signal t1 <== (idxBits.out[0] - p01) * (L[1] - L[0]);
    signal t2 <== (idxBits.out[1] - p01) * (L[2] - L[0]);
    signal t3 <== p01 * (L[3] - L[0]);
    signal anchor <== L[0] + t1 + t2 + t3;

    // 3. Single-Division Chamber Pade-[1/1] Residual: q = floor(2 * WAD * rem / (u + S_sq))
    signal den <== u + S_sq;
    signal q;
    signal e;
    q <-- (2 * WAD * rem) \ den;
    e <-- (2 * WAD * rem) % den;

    q * den === 2 * WAD * rem - e;

    // Prove 0 <= e < den (den < 2048 = 2^11)
    component eRange = Num2BitsStrict(11);
    eRange.in <== e;

    component eLtDen = Num2BitsStrict(11);
    eLtDen.in <== den - 1 - e;

    lnWad <== anchor + q;
}

function isqrt_witness(x) {
    var r = 16;
    while ((r + 1) * (r + 1) <= x) {
        r += 1;
    }
    return r;
}

component main {public [u]} = GlogZKChamber16();
