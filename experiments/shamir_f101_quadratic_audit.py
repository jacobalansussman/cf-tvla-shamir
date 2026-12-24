#!/usr/bin/env python3
"""Prime-Field Shamir Quadratic Leakage Case Study (Section 4.3, Table 3).

Deterministic Python 3.9+ stdlib script (seed 20265501) reproducing:
  1. Small-hardware Shamir reconstruction over F_101 and F_257 vs. GF(2^8) 1-bit break.
  2. Half-circle 1-bit linear leakage harmonic decay (2/pi)^t < 0.64^t over F_257.
  3. Exact exhaustive enumeration over all 101^2 = 10,201 sharings in F_101 for (t=3, n=5)
     and software Monte Carlo simulation of noisy 5-share traces (sigma = 0.15, N = 4000/class)
     comparing 1st/2nd-order TVLA against 5D CF-TVLA at (pi, pi, pi, pi, pi).
"""

import math
import random


def poly_eval_mod(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def shamir_share(secret, t, n, p, rng):
    coeffs = [secret % p] + [rng.randrange(p) for _ in range(t - 1)]
    return [(i, poly_eval_mod(coeffs, i, p)) for i in range(1, n + 1)]


def lagrange_reconstruct(subset, p):
    total = 0
    k = len(subset)
    for i in range(k):
        xi, yi = subset[i]
        num, den = 1, 1
        for j in range(k):
            if i != j:
                xj = subset[j][0]
                num = (num * (-xj)) % p
                den = (den * (xi - xj)) % p
        total = (total + yi * num * pow(den, -1, p)) % p
    return total


def gf256_mul(a, b):
    res = 0
    for _ in range(8):
        if b & 1:
            res ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return res


def gf256_inv(a):
    res, e = 1, 254
    while e > 0:
        if e & 1:
            res = gf256_mul(res, a)
        a = gf256_mul(a, a)
        e >>= 1
    return res


def welch_t(a, b):
    na, nb = len(a), len(b)
    ma, mb = sum(a) / na, sum(b) / nb
    va = sum((x - ma) ** 2 for x in a) / (na - 1)
    vb = sum((x - mb) ** 2 for x in b) / (nb - 1)
    return (ma - mb) / (math.sqrt(va / na + vb / nb) + 1e-12)


def run_part_a(rng):
    print("\n[Part A] Small-Hardware Shamir over F_101 & F_257 vs. GF(2^8) Baseline")
    for t, n, p in [(2, 5, 101), (3, 5, 101), (3, 7, 101), (2, 5, 257), (3, 5, 257), (3, 7, 257)]:
        for _ in range(150):
            s = rng.randrange(p)
            shares = shamir_share(s, t, n, p, rng)
            assert lagrange_reconstruct(rng.sample(shares, t), p) == s
        print(f"  (t={t}, n={n}, p={p:3d}) | reconstruct OK | 2t-1 <= n: {2 * t - 1 <= n}")

    pts_bin = [1, 2, 3]
    lam_bin = []
    for i, xi in enumerate(pts_bin):
        num, den = 1, 1
        for j, xj in enumerate(pts_bin):
            if i != j:
                num = gf256_mul(num, xj)
                den = gf256_mul(den, xi ^ xj)
        lam_bin.append(gf256_mul(num, gf256_inv(den)))

    hits = 0
    for _ in range(500):
        s, u, v = rng.randrange(256), rng.randrange(256), rng.randrange(256)
        leaked_xor = 0
        for xi, li in zip(pts_bin, lam_bin):
            si = s ^ gf256_mul(u, xi) ^ gf256_mul(v, gf256_mul(xi, xi))
            leaked_xor ^= gf256_mul(li, si) & 1
        if leaked_xor == (s & 1):
            hits += 1
    assert hits == 500
    print(f"  GF(2^8) (t=3, n=5) 1-bit LSB recovery: {hits}/500 (100.0%)")


def run_part_b(rng):
    print("\n[Part B] Half-Circle 1-Bit Linear Harmonic Decay (p = 257, t = 1..5)")
    p = 257
    two_over_pi = 2.0 / math.pi
    chi = [1.0 if math.cos(2.0 * math.pi * y / p) >= 0.0 else -1.0 for y in range(p)]
    hat_chi = [
        sum(chi[y] * math.cos(2.0 * math.pi * k * y / p) for y in range(p)) / p
        for k in range(p)
    ]
    for t in range(1, 6):
        coeffs = [((-1) ** (j - 1)) * math.comb(t, j) for j in range(1, t + 1)]
        for _ in range(30):
            s_chk = rng.randrange(p)
            shares = shamir_share(s_chk, t, t, p, rng)
            assert sum(c * y for c, (_, y) in zip(coeffs, shares)) % p == s_chk
        p_xor0_s0 = 0.5 + 0.5 * sum(hat_chi[k] ** t for k in range(p))
        s_opp = (p - 1) // 2
        p_xor0_sopp = 0.5 + 0.5 * sum(
            (hat_chi[k] ** t) * math.cos(2.0 * math.pi * k * s_opp / p) for k in range(p)
        )
        a1_exact = hat_chi[1] ** t
        bound_064 = (64 / 100) ** t
        mc_n = 12000
        mc_hits_0 = 0
        mc_hits_opp = 0
        for _ in range(mc_n):
            sh0 = shamir_share(0, t, t, p, rng)
            xor0 = 0
            for c, (_, val) in zip(coeffs, sh0):
                xor0 ^= 1 if chi[(c * val) % p] < 0 else 0
            mc_hits_0 += xor0 == 0

            sh1 = shamir_share(s_opp, t, t, p, rng)
            xor1 = 0
            for c, (_, val) in zip(coeffs, sh1):
                xor1 ^= 1 if chi[(c * val) % p] < 0 else 0
            mc_hits_opp += xor1 == 0
        assert abs(mc_hits_0 / mc_n - p_xor0_s0) < 0.025
        assert abs(mc_hits_opp / mc_n - p_xor0_sopp) < 0.025
        assert abs(a1_exact - two_over_pi ** t) < 0.005
        assert a1_exact < bound_064
        print(f"  t={t} | A1={a1_exact:.4f} vs (2/pi)^t={two_over_pi**t:.4f} < 0.64^t={bound_064:.4f}")


def run_part_c(rng):
    print("\n[Part C] F_101 (t=3, n=5) Exact Enumeration + Simulated Noisy 5D CF-TVLA (Table 3)")
    p = 101
    points = (1, 2, 3, 4, 5)
    coeffs = (5, -10, 10, -5, 1)
    for _ in range(200):
        s, u, v = rng.randrange(p), rng.randrange(p), rng.randrange(p)
        lhs = sum(c * ((s + u * x + v * x * x) % p) ** 2 for c, x in zip(coeffs, points)) % p
        assert lhs == (s * s) % p

    tables = [
        [1 if math.cos(2.0 * math.pi * ((c * x * x) % p) / p) < 0.0 else 0 for x in range(p)]
        for c in coeffs
    ]
    max_table_lin = max(
        math.hypot(
            sum((1.0 - 2.0 * tab[x]) * math.cos(2.0 * math.pi * k * x / p) for x in range(p)) / p,
            sum((1.0 - 2.0 * tab[x]) * math.sin(2.0 * math.pi * k * x / p) for x in range(p)) / p,
        )
        for tab in tables
        for k in range(1, p)
    )
    t0, t1, t2, t3, t4 = tables
    offsets = [
        (
            (u * 1 + v * 1) % p,
            (u * 2 + v * 4) % p,
            (u * 3 + v * 9) % p,
            (u * 4 + v * 16) % p,
            (u * 5 + v * 25) % p,
        )
        for u in range(p)
        for v in range(p)
    ]
    n_sharings = p * p
    exact_p0 = []
    for s in range(p):
        r0, r1, r2 = t0[s:] + t0[:s], t1[s:] + t1[:s], t2[s:] + t2[:s]
        r3, r4 = t3[s:] + t3[:s], t4[s:] + t4[:s]
        ones = sum(r0[z0] ^ r1[z1] ^ r2[z2] ^ r3[z3] ^ r4[z4] for z0, z1, z2, z3, z4 in offsets)
        exact_p0.append(1.0 - ones / n_sharings)

    centered = [val - 0.5 for val in exact_p0]
    max_linear_s_amp = max(
        math.hypot(
            sum(centered[s] * math.cos(2.0 * math.pi * k * s / p) for s in range(p)) / p,
            sum(centered[s] * math.sin(2.0 * math.pi * k * s / p) for s in range(p)) / p,
        )
        for k in range(1, p)
    )
    amp_asymp = (2.0 / math.pi) ** 5
    cos_s2 = [math.cos(2.0 * math.pi * ((s * s) % p) / p) for s in range(p)]
    quad_amp = sum(y * c for y, c in zip(centered, cos_s2)) / sum(c * c for c in cos_s2)
    quad_r2 = 1.0 - sum((y - quad_amp * c) ** 2 for y, c in zip(centered, cos_s2)) / sum(
        y * y for y in centered
    )
    ols_max_err = max(abs(y - quad_amp * c) for y, c in zip(centered, cos_s2))
    asymp_max_err = max(abs(y - amp_asymp * c) for y, c in zip(centered, cos_s2))
    print(f"  Exact enum (p^2={n_sharings:,} sharings/secret):")
    print(f"    * Indiv. share max linear corr: {max_table_lin:.4f} (noise floor 2/sqrt(p)={2/math.sqrt(p):.4f})")
    print(f"    * P(XOR=0|s) range:             [{min(exact_p0):.4f}, {max(exact_p0):.4f}]")
    print(f"    * Centered bias range:          [{min(centered):+.4f}, {max(centered):+.4f}]")
    print(f"    * Linear amp vs s:              {max_linear_s_amp:.4f}")
    print(
        f"    * Quad cosine vs s^2:           amp={quad_amp:.4f}, R^2={quad_r2:.4f}, "
        f"OLS max err={ols_max_err:.4f}, asymp max dev={asymp_max_err:.4f}"
    )

    s0 = 0
    s1 = min(range(1, p), key=lambda s: math.cos(2.0 * math.pi * ((s * s) % p) / p))
    sigma = 0.15
    n_traces = 4000

    def sample_noisy_5share(secret, count):
        traces = []
        for _ in range(count):
            u, v = rng.randrange(p), rng.randrange(p)
            traces.append(
                [
                    tables[i][(secret + u * x + v * x * x) % p] + rng.gauss(0.0, sigma)
                    for i, x in enumerate(points)
                ]
            )
        return traces

    tr0 = sample_noisy_5share(s0, n_traces)
    tr1 = sample_noisy_5share(s1, n_traces)
    tr0_ctrl = sample_noisy_5share(s0, n_traces)
    max_t1 = max(
        abs(welch_t([v[i] ** deg for v in tr0], [v[i] ** deg for v in tr1]))
        for i in range(5)
        for deg in (1, 2, 3)
    )
    max_t2 = max(
        abs(welch_t([v[i] * v[j] for v in tr0], [v[i] * v[j] for v in tr1]))
        for i in range(5)
        for j in range(i + 1, 5)
    )
    cf0 = [math.cos(math.pi * sum(v)) for v in tr0]
    cf1 = [math.cos(math.pi * sum(v)) for v in tr1]
    cf0_ctrl = [math.cos(math.pi * sum(v)) for v in tr0_ctrl]
    z_cftvla = abs(welch_t(cf0, cf1))
    z_ctrl = abs(welch_t(cf0, cf0_ctrl))
    emp_gap = (sum(cf0) / n_traces) - (sum(cf1) / n_traces)
    damping = math.exp(-0.5 * 5.0 * (math.pi * sigma) ** 2)
    theory_gap = ((2.0 * exact_p0[s0] - 1.0) - (2.0 * exact_p0[s1] - 1.0)) * damping
    print(
        f"  Sim noisy 5-share (sigma={sigma}, N={n_traces}): "
        f"1st-ord |t|={max_t1:.2f}, 2nd-ord |t|={max_t2:.2f}, "
        f"5D CF-TVLA |z|={z_cftvla:.2f}, ctrl |z|={z_ctrl:.2f}"
    )
    print(
        f"    * Damped gap: sim={emp_gap:.4f} vs analytical={theory_gap:.4f} (damping={damping:.4f})"
    )
    assert max_t1 < 4.5 and max_t2 < 4.5 and z_cftvla > 10.0 and z_ctrl < 4.5


def main():
    rng = random.Random(20265501)
    run_part_a(rng)
    run_part_b(rng)
    run_part_c(rng)
    print("\nALL SHAMIR F_101 CASE STUDY ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
