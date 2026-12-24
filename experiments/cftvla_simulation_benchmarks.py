#!/usr/bin/env python3
"""Software Monte Carlo simulations reproducing Tables 1 and 2 of Section 3.4:
Classical TVLA vs. Characteristic-Function TVLA (CF-TVLA) on synthetic noise models.

All benchmarks in this script are deterministic Python stdlib software Monte Carlo
simulations (seed 20262801) under synthetic additive Gaussian noise N(0, sigma^2),
not physical silicon oscilloscope captures.

Note: Passing a finite frequency-grid CF-TVLA scan establishes absence of detectable
mean-character separation only on the sampled grid Omega; an unconditional
all-classifier accuracy ceiling requires either full discrete DFT coverage
(Theorem 3.4) or an explicit spectral tail bound.
"""

import math
import random


def welch_t(a, b):
    na, nb = len(a), len(b)
    ma, mb = sum(a) / na, sum(b) / nb
    va = sum((x - ma) ** 2 for x in a) / (na - 1)
    vb = sum((x - mb) ** 2 for x in b) / (nb - 1)
    return (ma - mb) / (math.sqrt(va / na + vb / nb) + 1e-12)


def cf_tvla_1d_scan(xs0, xs1, omegas):
    """Finite-grid 1D CF-TVLA scan returning (max_z, best_omega, max_diff)."""
    best = (0.0, 0.0, 0.0)
    for w in omegas:
        c0 = [math.cos(w * x) for x in xs0]
        c1 = [math.cos(w * x) for x in xs1]
        s0 = [math.sin(w * x) for x in xs0]
        s1 = [math.sin(w * x) for x in xs1]
        z = max(abs(welch_t(c0, c1)), abs(welch_t(s0, s1)))
        diff = math.hypot(
            sum(c1) / len(c1) - sum(c0) / len(c0),
            sum(s1) / len(s1) - sum(s0) / len(s0),
        )
        if z > best[0]:
            best = (z, w, diff)
    return best


def cf_tvla_2d_scan(pts0, pts1, grid_w):
    """Finite-grid 2D CF-TVLA scan on simulated pairs (x1, x2)."""
    best = (0.0, (0.0, 0.0), 0.0)
    for w1 in grid_w:
        for w2 in grid_w:
            if w1 == 0.0 and w2 == 0.0:
                continue
            c0 = [math.cos(w1 * p[0] + w2 * p[1]) for p in pts0]
            c1 = [math.cos(w1 * p[0] + w2 * p[1]) for p in pts1]
            s0 = [math.sin(w1 * p[0] + w2 * p[1]) for p in pts0]
            s1 = [math.sin(w1 * p[0] + w2 * p[1]) for p in pts1]
            z = max(abs(welch_t(c0, c1)), abs(welch_t(s0, s1)))
            diff = math.hypot(
                sum(c1) / len(c1) - sum(c0) / len(c0),
                sum(s1) / len(s1) - sum(s0) / len(s0),
            )
            if z > best[0]:
                best = (z, (w1, w2), diff)
    return best


def exact_gaussian_smoothed_tv_1d(d0_vals, d0_w, d1_vals, d1_w, sigma):
    """Numerical quadrature of TV(D0 * N(0, sigma^2), D1 * N(0, sigma^2))."""
    p0_tot = sum(d0_w)
    p1_tot = sum(d1_w)
    inv_norm = 1.0 / (math.sqrt(2.0 * math.pi) * sigma)
    lo, hi, steps = -8.0, 8.0, 1600
    dx = (hi - lo) / steps
    l1 = 0.0
    for i in range(steps):
        x = lo + (i + 0.5) * dx
        f0 = sum(
            (w / p0_tot) * inv_norm * math.exp(-0.5 * ((x - v) / sigma) ** 2)
            for v, w in zip(d0_vals, d0_w)
        )
        f1 = sum(
            (w / p1_tot) * inv_norm * math.exp(-0.5 * ((x - v) / sigma) ** 2)
            for v, w in zip(d1_vals, d1_w)
        )
        l1 += abs(f0 - f1) * dx
    return 0.5 * l1


def main():
    print("=" * 84)
    print("CF-TVLA SOFTWARE MONTE CARLO SIMULATIONS (TABLES 1 & 2, SEED 20262801)")
    print("=" * 84)
    rng = random.Random(20262801)
    d0_vals, d0_w = [-3, -1, 1, 3], [16, 48, 48, 16]
    d1_vals, d1_w = [-4, -2, 0, 2, 4], [3, 36, 50, 36, 3]

    def sample_comb(sec, n_s, sigma):
        vals, wts = (d1_vals, d1_w) if sec == 1 else (d0_vals, d0_w)
        return [rng.choices(vals, weights=wts, k=1)[0] + rng.gauss(0, sigma) for _ in range(n_s)]

    # Table 1, Row 1: Simulated Target A (5th-order comb, sigma = 0.25)
    a0, a1 = sample_comb(0, 1200, 0.25), sample_comb(1, 1200, 0.25)
    max_t_comb = max(abs(welch_t([x ** k for x in a0], [x ** k for x in a1])) for k in range(1, 6))
    omegas_1d = [0.25 * math.pi * m for m in range(1, 17)]
    z_a, w_a, diff_a = cf_tvla_1d_scan(a0, a1, omegas_1d)
    tv_a = exact_gaussian_smoothed_tv_1d(d0_vals, d0_w, d1_vals, d1_w, 0.25)
    print("  [Simulated Target A: 5th-order comb, sigma=0.25, N=1200/class]")
    print(f"    Classical 1..5 TVLA max |t| = {max_t_comb:5.2f} (<4.5 PASS)")
    print(f"    CF-TVLA scan max |z|        = {z_a:5.1f} at omega={w_a/math.pi:.2f}*pi (|dphi|={diff_a:.3f})")
    print(f"    Quadrature Bayes ceiling    = {100*(0.5+0.5*tv_a):.2f}% (TV = {tv_a:.4f})")
    assert max_t_comb < 4.5 and z_a > 50.0 and abs(w_a - math.pi) < 1e-6

    # Table 1, Row 2: Simulated Target B (2D Dual-Rail XOR checkerboard, sigma = 0.25)
    def sample_xor(sec, n_s, sigma=0.25):
        pts = [(-1.0, -1.0), (1.0, 1.0)] if sec == 1 else [(-1.0, 1.0), (1.0, -1.0)]
        return [
            [u + rng.gauss(0, sigma), v + rng.gauss(0, sigma)]
            for u, v in (pts[rng.randrange(2)] for _ in range(n_s))
        ]

    b0, b1 = sample_xor(0, 1200), sample_xor(1, 1200)
    max_t_xor = max(
        max(abs(welch_t([p[0] ** k for p in b0], [p[0] ** k for p in b1])) for k in range(1, 5)),
        max(abs(welch_t([p[1] ** k for p in b0], [p[1] ** k for p in b1])) for k in range(1, 5)),
    )
    grid_w = [0.0, 0.5 * math.pi, math.pi]
    z_b, (w1_b, w2_b), diff_b = cf_tvla_2d_scan(b0, b1, grid_w)
    print("\n  [Simulated Target B: 2D Dual-Rail XOR checkerboard, sigma=0.25, N=1200/class]")
    print(f"    Classical 1D TVLA max |t|   = {max_t_xor:5.2f} (<4.5 PASS)")
    print(f"    2D CF-TVLA scan max |z|     = {z_b:5.1f} at w=({w1_b/math.pi:.1f}pi, {w2_b/math.pi:.1f}pi) (|dphi|={diff_b:.3f})")
    assert max_t_xor < 4.5 and z_b > 50.0

    # Table 1, Row 3: Simulated Control (D0 vs D0)
    s0, s1 = sample_comb(0, 1200, 0.25), sample_comb(0, 1200, 0.25)
    z_sec, w_sec, diff_sec = cf_tvla_1d_scan(s0, s1, omegas_1d)
    print("\n  [Simulated Control: D0 vs D0, sigma=0.25, N=1200/class]")
    print(f"    CF-TVLA scan max |z|        = {z_sec:5.2f} (<4.5 PASS, peak omega={w_sec/math.pi:.2f}*pi, max |dphi|={diff_sec:.4f})")
    assert z_sec < 4.5

    # Table 2: Gaussian damping sweep across sigma in {0.25, 0.50, 0.80, 1.00}
    print("\n  [Table 2: Gaussian Damping Sweep (N=4000 simulated traces/class)]")
    prev_tv = 1.0
    for sig in (0.25, 0.50, 0.80, 1.00):
        x0, x1 = sample_comb(0, 4000, sig), sample_comb(1, 4000, sig)
        emp_diff = abs(
            sum(math.cos(math.pi * x) for x in x1) / len(x1)
            - sum(math.cos(math.pi * x) for x in x0) / len(x0)
        )
        exact_diff = 2.0 * math.exp(-0.5 * (sig * math.pi) ** 2)
        tv = exact_gaussian_smoothed_tv_1d(d0_vals, d0_w, d1_vals, d1_w, sig)
        print(
            f"    sigma={sig:.2f} | sim |dphi(pi)|={emp_diff:.4f} vs exact={exact_diff:.4f} "
            f"| TV={tv:.4f} | Acc ceiling={100*(0.5+0.5*tv):.2f}%"
        )
        assert abs(emp_diff - exact_diff) < 0.06
        assert tv < prev_tv
        prev_tv = tv

    print("\nALL CF-TVLA SIMULATION BENCHMARKS PASSED.")


if __name__ == "__main__":
    main()
