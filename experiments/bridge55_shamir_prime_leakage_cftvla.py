#!/usr/bin/env python3
"""
Bridge 55: Prime-Field Shamir Leakage Resilience (`000096`), Quadratic-Relation
CF-TVLA Detection (Bridge 28), and `tools/ct`-Style Constant-Time Hardware Audit
================================================================================
Applies two concrete findings from `github.com/anthropics/crypto-notes`:
  1. Note `000096-shamir-prime-field-leakage-resilient`:
     - Proves Shamir's scheme over any prime field F_p survives 1-bit leakage from
       every share at any constant threshold ratio t/n with advantage <= 0.64^t,
       BUT requires doubly-exponential n > 2^(2^450) parties (giving NO concrete
       bound for real small-n hardware schemes like t=2,3 and n=5,7!).
     - Exhibits the exact `(2/pi)^t = 0.6366^t` half-circle linear attack decay
       AND the **quadratic-relation attack** (`s^2 = sum c_i s_i^2 mod p` for
       `n >= 2t - 1`, e.g. t=3, n=5) which looks like noise to linear Fourier
       tests yet creates an exact `(2/pi)^5` cosine wave in `s^2 mod p`!
  2. `tools/ct` (Constant-Time Taint & Timing Verification Suite):
     - Static taint-class audit (branches, table addresses, div/mod, float,
       volatile sinks) + `dudect`/`tools/ct`-style interleaved, local-median-
       detrended, 2-stage replicated timing harness (`|t| > 4.5` flag, `> 3.5`
       standing).

Four integrated parts (Python 3.9+ stdlib + system `cc`, deterministic seeds):
  Part A: Prime-field Shamir over F_101 & F_257 for realistic hardware sizes
          `(t=2, n=5)`, `(t=3, n=5)`, `(t=3, n=7)` vs. GF(2^8) binary break &
          `000096`'s vacuous `2^(2^450)` threshold.
  Part B: Exact linear half-circle 1-bit leakage attack across `t = 1..5`,
          confirming exact `(2/pi)^t = 0.6366^t < 0.64^t` harmonic decay.
  Part C: `000096` quadratic-relation attack (`t=3, n=5`, `s^2 = 5 s_1^2 - 10 s_2^2
          + 10 s_3^2 - 5 s_4^2 + s_5^2 mod p`): exact enumeration over F_101,
          linear Fourier blindness vs. cosine wave in `s^2`, and 5D CF-TVLA
          (Bridge 28) catching noisy 5-share traces while 1st- & 2nd-order TVLA
          register blind PASS!
  Part D: Static + live compiled C99 `tools/ct`-style constant-time audit of
          `experiments/sqisign_sp4_bench.c` and `hardware/cw_husky_cftvla_target.c`.
"""
import math
import random
import re
import subprocess
from pathlib import Path


# ---------------------------------------------------------------------------
# Finite-field Shamir & Lagrange utilities (pure stdlib)
# ---------------------------------------------------------------------------

def poly_eval_mod(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def shamir_share(secret, t, n, p, rng):
    """Return shares [(1, s_1), ..., (n, s_n)] for degree-(t-1) polynomial over F_p."""
    coeffs = [secret % p] + [rng.randrange(p) for _ in range(t - 1)]
    return [(i, poly_eval_mod(coeffs, i, p)) for i in range(1, n + 1)]


def lagrange_reconstruct(subset, p):
    """Reconstruct f(0) mod p from t points (x_i, y_i) over F_p."""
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
    """Exact multiplication in GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)."""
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


def gf256_pow(a, e):
    res = 1
    while e > 0:
        if e & 1:
            res = gf256_mul(res, a)
        a = gf256_mul(a, a)
        e >>= 1
    return res


def gf256_inv(a):
    return gf256_pow(a, 254)


def welch_t(a, b):
    na, nb = len(a), len(b)
    ma, mb = sum(a) / na, sum(b) / nb
    va = sum((x - ma) ** 2 for x in a) / (na - 1)
    vb = sum((x - mb) ** 2 for x in b) / (nb - 1)
    return (ma - mb) / (math.sqrt(va / na + vb / nb) + 1e-12)


# ---------------------------------------------------------------------------
# Part A: Prime-Field Shamir for Small Hardware Parameters vs GF(2^8) & 000096
# ---------------------------------------------------------------------------

def run_part_a(rng):
    print("\n[PART A] Prime-Field Shamir over F_101 & F_257 (Realistic Hardware n=5,7 vs. 000096)")
    configs = [(2, 5, 101), (3, 5, 101), (3, 7, 101), (2, 5, 257), (3, 5, 257), (3, 7, 257)]
    for t, n, p in configs:
        ok = 0
        trials = 150
        for _ in range(trials):
            s = rng.randrange(p)
            shares = shamir_share(s, t, n, p, rng)
            subset = rng.sample(shares, t)
            if lagrange_reconstruct(subset, p) == s:
                ok += 1
        assert ok == trials, f"Shamir reconstruction failed for (t={t}, n={n}, p={p})"
        quad_avail = (2 * t - 1 <= n)
        print(
            f"  (t={t}, n={n}, p={p:3d}) | ratio t/n={t/n:.3f} | "
            f"reconstruct={ok}/{trials} OK | quad relation (2t-1={2*t-1}<=n): {str(quad_avail):5s} | "
            f"000096 bound (needs n>2^(2^450)): VACUOUS"
        )

    # Contrast: GF(2^8) Shamir with t=3, n=5 breaks with 100% advantage from 1-bit LSB leak!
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
    bin_trials = 500
    for _ in range(bin_trials):
        s = rng.randrange(256)
        u, v = rng.randrange(256), rng.randrange(256)
        leaked_xor = 0
        for xi, li in zip(pts_bin, lam_bin):
            si = s ^ gf256_mul(u, xi) ^ gf256_mul(v, gf256_mul(xi, xi))
            term = gf256_mul(li, si)
            leaked_xor ^= (term & 1)  # 1-bit LSB leak of each weighted share!
        if leaked_xor == (s & 1):
            hits += 1
    assert hits == bin_trials
    print(f"  GF(2^8) contrast (t=3, n=5, 1-bit LSB leak): LSB recovery = {hits}/{bin_trials} (100.0%, adv = 1.0000!)")


# ---------------------------------------------------------------------------
# Part B: Exact Linear Half-Circle 1-Bit Leakage Decay (2/pi)^t = 0.6366^t
# ---------------------------------------------------------------------------

def run_part_b(rng):
    print("\n[PART B] Exact Linear Half-Circle 1-Bit Leakage Decay Across t = 1..5 (p = 257)")
    p = 257
    two_over_pi = 2.0 / math.pi

    # Half-circle indicator on F_p: chi(y) = +1 if cos(2*pi*y/p) >= 0 else -1
    chi = [1.0 if math.cos(2.0 * math.pi * y / p) >= 0.0 else -1.0 for y in range(p)]

    # Exact discrete Fourier coefficients hat_chi(k) = (1/p) sum_y chi(y) exp(-2*pi*i*k*y/p)
    # Since chi is even (cos(-theta) = cos(theta)), hat_chi(k) is purely real!
    hat_chi = [
        sum(chi[y] * math.cos(2.0 * math.pi * k * y / p) for y in range(p)) / p
        for k in range(p)
    ]

    prev_a1 = None
    a1_list = []
    for t in range(1, 6):
        # Exact binomial Lagrange coefficients for evaluation points (1..t): c_j = (-1)^(j-1) * comb(t, j)
        coeffs = [((-1) ** (j - 1)) * math.comb(t, j) for j in range(1, t + 1)]
        # Verify exact algebraic linear reconstruction identity mod p
        for _ in range(30):
            s_chk = rng.randrange(p)
            shares = shamir_share(s_chk, t, t, p, rng)
            rec = sum(c * y for c, (_, y) in zip(coeffs, shares)) % p
            assert rec == s_chk

        # Exact convolution over F_p via DFT: E[prod chi(y_j) | sum y_j = s] = sum_k hat_chi(k)^t cos(2*pi*k*s/p)
        p_xor0_s0 = 0.5 + 0.5 * sum(hat_chi[k] ** t for k in range(p))
        s_opp = (p - 1) // 2
        p_xor0_sopp = 0.5 + 0.5 * sum(
            (hat_chi[k] ** t) * math.cos(2.0 * math.pi * k * s_opp / p) for k in range(p)
        )
        # Exact 1st-harmonic Fourier amplitude A_1(t) = hat_chi(1)^t (equals (2/pi)^t as p -> inf!)
        a1_exact = hat_chi[1] ** t
        a1_theory = two_over_pi ** t
        bound_064 = (64 / 100) ** t
        ratio_str = f"{a1_exact / prev_a1:.4f}" if prev_a1 is not None else "  --- "
        if prev_a1 is not None:
            assert abs(a1_exact / prev_a1 - two_over_pi) < 0.005
        prev_a1 = a1_exact
        a1_list.append(a1_exact)

        # Direct Monte Carlo verification on Shamir shares (s = 0 vs s = (p-1)//2)
        mc_n = 12000
        mc_hits_0 = 0
        mc_hits_opp = 0
        for _ in range(mc_n):
            sh0 = shamir_share(0, t, t, p, rng)
            xor0 = 0
            for c, (_, val) in zip(coeffs, sh0):
                y = (c * val) % p
                xor0 ^= (1 if chi[y] < 0 else 0)
            if xor0 == 0:
                mc_hits_0 += 1

            sh1 = shamir_share(s_opp, t, t, p, rng)
            xor1 = 0
            for c, (_, val) in zip(coeffs, sh1):
                y = (c * val) % p
                xor1 ^= (1 if chi[y] < 0 else 0)
            if xor1 == 0:
                mc_hits_opp += 1

        emp_0 = mc_hits_0 / mc_n
        emp_opp = mc_hits_opp / mc_n
        assert abs(emp_0 - p_xor0_s0) < 0.025, f"MC mismatch s=0 at t={t}: {emp_0} vs {p_xor0_s0}"
        assert abs(emp_opp - p_xor0_sopp) < 0.025, f"MC mismatch s_opp at t={t}: {emp_opp} vs {p_xor0_sopp}"
        assert abs(a1_exact - a1_theory) < 0.005, f"1st harmonic mismatch at t={t}"
        assert a1_exact < bound_064, f"0.64^t upper bound failed at t={t}"

        print(
            f"  t={t} | A1_exact={a1_exact:.4f} vs (2/pi)^t={a1_theory:.4f} (ratio={ratio_str}) < 0.64^t={bound_064:.4f} | "
            f"P(XOR=0|s=0)={emp_0:.4f} (ex={p_xor0_s0:.4f}), s_opp={emp_opp:.4f} (ex={p_xor0_sopp:.4f})"
        )
    return a1_list


# ---------------------------------------------------------------------------
# Part C: 000096 Quadratic-Relation Attack (t=3, n=5) + CF-TVLA Detection
# ---------------------------------------------------------------------------

def run_part_c(rng):
    print("\n[PART C] 000096 Quadratic-Relation Attack (t=3, n=5) + Bridge 28 5D CF-TVLA Audit")
    p = 101
    points = (1, 2, 3, 4, 5)
    coeffs = (5, -10, 10, -5, 1)  # Exact identity: s^2 = sum c_i * f(i)^2 (for deg f <= 2)

    # 1. Verify exact quadratic relation across random sharings over F_101
    for _ in range(200):
        s = rng.randrange(p)
        u, v = rng.randrange(p), rng.randrange(p)
        lhs = sum(c * ((s + u * x + v * x * x) % p) ** 2 for c, x in zip(coeffs, points)) % p
        assert lhs == (s * s) % p

    # 2. Build 1-bit half-circle leakage tables on each party's quadratic summand c_i * x^2 mod p
    tables = [
        [1 if math.cos(2.0 * math.pi * ((c * x * x) % p) / p) < 0.0 else 0 for x in range(p)]
        for c in coeffs
    ]

    # 3. Linear Fourier test on individual leakage tables (matches 000096 five_parties.py)
    max_table_lin = 0.0
    for tab in tables:
        pm = [1.0 - 2.0 * b for b in tab]
        for k in range(1, p):
            re_v = sum(pm[x] * math.cos(2.0 * math.pi * k * x / p) for x in range(p)) / p
            im_v = sum(pm[x] * math.sin(2.0 * math.pi * k * x / p) for x in range(p)) / p
            amp = math.hypot(re_v, im_v)
            if amp > max_table_lin:
                max_table_lin = amp

    # 4. Exact enumeration over ALL p^2 = 10,201 sharings (u, v) for EVERY secret s in F_101
    #    Precompute zero-secret share offsets z_i(u,v) = (u*i + v*i^2) mod p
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
        # Rotate tables by +s once per secret for fast lookup
        r0 = t0[s:] + t0[:s]
        r1 = t1[s:] + t1[:s]
        r2 = t2[s:] + t2[:s]
        r3 = t3[s:] + t3[:s]
        r4 = t4[s:] + t4[:s]
        ones = 0
        for z0, z1, z2, z3, z4 in offsets:
            ones += r0[z0] ^ r1[z1] ^ r2[z2] ^ r3[z3] ^ r4[z4]
        exact_p0.append(1.0 - ones / n_sharings)

    # 5. Compare linear Fourier spectrum against s vs. exact quadratic cosine wave against s^2 mod p
    centered = [val - 0.5 for val in exact_p0]
    max_linear_s_amp = 0.0
    for k in range(1, p):
        re_v = sum(centered[s] * math.cos(2.0 * math.pi * k * s / p) for s in range(p)) / p
        im_v = sum(centered[s] * math.sin(2.0 * math.pi * k * s / p) for s in range(p)) / p
        amp = math.hypot(re_v, im_v)
        if amp > max_linear_s_amp:
            max_linear_s_amp = amp

    amp_theory_q5 = (2.0 / math.pi) ** 5
    cos_s2 = [math.cos(2.0 * math.pi * ((s * s) % p) / p) for s in range(p)]
    preds = [0.5 + amp_theory_q5 * c for c in cos_s2]
    max_pred_err = max(abs(a - b) for a, b in zip(exact_p0, preds))
    # Exact OLS cosine amplitude against cos(2*pi*s^2/p) (accounts for finite-p Gauss sum in sum cos^2)
    quad_amp = sum(y * c for y, c in zip(centered, cos_s2)) / sum(c * c for c in cos_s2)
    ss_tot = sum(y * y for y in centered)
    ss_res = sum((y - quad_amp * c) ** 2 for y, c in zip(centered, cos_s2))
    quad_r2 = 1.0 - ss_res / ss_tot

    print(f"  Exact enumeration over all p^2 = {n_sharings:,} sharings for all p = {p} secrets:")
    print(f"    * Individual share max linear Fourier corr: {max_table_lin:.4f} (noise floor ~2/sqrt(p)={2/math.sqrt(p):.4f})")
    print(f"    * P(XOR=0 | s) range:                       [{min(exact_p0):.4f}, {max(exact_p0):.4f}] (theory: [0.3954, 0.6046])")
    print(f"    * Linear Fourier max amplitude vs s:        {max_linear_s_amp:.4f} (NEAR-NOISE!)")
    print(f"    * Quadratic cosine fit vs s^2:              amp={quad_amp:.4f} vs (2/pi)^5={amp_theory_q5:.4f}, R^2={quad_r2:.4f} (max err={max_pred_err:.4f})")

    assert max_table_lin < 0.25
    assert max_linear_s_amp < 0.025
    assert abs(quad_amp - amp_theory_q5) < 0.015
    assert quad_r2 > 0.95
    assert max_pred_err < 0.030

    # 6. Bridge 28 Multi-Share CF-TVLA Hardware Trace Detection vs. 1st- & 2nd-Order Classical TVLA
    # Pick s0 = 0 (s0^2 = 0 -> cos = +1) and s1 minimizing cos(2*pi*s1^2/p) (~ -1)
    s0 = 0
    s1 = min(range(1, p), key=lambda s: math.cos(2.0 * math.pi * ((s * s) % p) / p))
    sigma = 0.15
    n_traces = 4000

    def sample_noisy_5share(secret, count):
        traces = []
        for _ in range(count):
            u, v = rng.randrange(p), rng.randrange(p)
            vec = []
            for i, x in enumerate(points):
                share = (secret + u * x + v * x * x) % p
                bit = tables[i][share]
                vec.append(bit + rng.gauss(0.0, sigma))
            traces.append(vec)
        return traces

    tr0 = sample_noisy_5share(s0, n_traces)
    tr1 = sample_noisy_5share(s1, n_traces)
    tr0_ctrl = sample_noisy_5share(s0, n_traces)

    # 1st-order univariate TVLA (moments 1..3 on every individual share)
    max_t1 = max(
        abs(welch_t([v[i] ** deg for v in tr0], [v[i] ** deg for v in tr1]))
        for i in range(5)
        for deg in (1, 2, 3)
    )
    # 2nd-order bivariate TVLA (product y_i * y_j across all C(5,2)=10 pairs)
    max_t2 = max(
        abs(welch_t([v[i] * v[j] for v in tr0], [v[i] * v[j] for v in tr1]))
        for i in range(5)
        for j in range(i + 1, 5)
    )
    # Bridge 28 5D CF-TVLA probe at omega = (pi, pi, pi, pi, pi): cos(pi * sum y_i)
    cf0 = [math.cos(math.pi * sum(v)) for v in tr0]
    cf1 = [math.cos(math.pi * sum(v)) for v in tr1]
    cf0_ctrl = [math.cos(math.pi * sum(v)) for v in tr0_ctrl]
    z_cftvla = abs(welch_t(cf0, cf1))
    z_ctrl = abs(welch_t(cf0, cf0_ctrl))
    emp_gap = (sum(cf0) / n_traces) - (sum(cf1) / n_traces)
    damping = math.exp(-0.5 * 5.0 * (math.pi * sigma) ** 2)
    theory_gap = ((2.0 * exact_p0[s0] - 1.0) - (2.0 * exact_p0[s1] - 1.0)) * damping

    print(f"  Noisy 5-share hardware traces (s0={s0} vs s1={s1}, s1^2 mod {p}={(s1*s1)%p}, sigma={sigma}, N={n_traces}):")
    print(f"    * 1st-order univariate TVLA (5 shares, deg 1..3): max |t| = {max_t1:5.2f} (<4.5 -> BLIND PASS!)")
    print(f"    * 2nd-order bivariate  TVLA (10 pairs, y_i*y_j):  max |t| = {max_t2:5.2f} (<4.5 -> BLIND PASS!)")
    print(f"    * Bridge 28 5D CF-TVLA at w=(pi,pi,pi,pi,pi):     |z|     = {z_cftvla:5.2f} (>>4.5 -> CAUGHT CLEANLY!)")
    print(f"      empirical damped gap = {emp_gap:.4f} vs exact = {theory_gap:.4f} (damping={damping:.4f})")
    print(f"    * Zero-leakage control (s0 vs s0):                |z|     = {z_ctrl:5.2f} (<4.5 -> CERTIFIED SAFE!)")

    assert max_t1 < 4.5, f"Unexpected 1st-order TVLA flag: {max_t1}"
    assert max_t2 < 4.5, f"Unexpected 2nd-order TVLA flag: {max_t2}"
    assert z_cftvla > 10.0, f"5D CF-TVLA failed to catch quadratic leak: {z_cftvla}"
    assert abs(emp_gap - theory_gap) < 0.05
    assert z_ctrl < 4.5, f"False positive on negative control: {z_ctrl}"

    return {
        "max_table_lin": max_table_lin,
        "max_linear_s_amp": max_linear_s_amp,
        "quad_amp": quad_amp,
        "quad_r2": quad_r2,
        "min_p0": min(exact_p0),
        "max_p0": max(exact_p0),
        "max_t1": max_t1,
        "max_t2": max_t2,
        "z_cftvla": z_cftvla,
        "z_ctrl": z_ctrl,
    }


# ---------------------------------------------------------------------------
# Part D: `tools/ct`-Style Static + Live Compiled Timing Constant-Time Audit
# ---------------------------------------------------------------------------

def strip_c_comments(src):
    src = re.sub(r"/\*.*?\*/", " ", src, flags=re.S)
    src = re.sub(r"//[^\n]*", " ", src)
    return src


def extract_c_function_body(src_clean, fn_name):
    """Extract brace-balanced body of C function `fn_name`."""
    m = re.search(rf"\b{re.escape(fn_name)}\s*\([^;{{}}]*\)\s*\{{", src_clean)
    assert m is not None, f"Function {fn_name} not found"
    start = m.end() - 1
    depth = 0
    for idx in range(start, len(src_clean)):
        ch = src_clean[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return src_clean[start + 1 : idx]
    raise RuntimeError(f"Unclosed braces in {fn_name}")


def audit_c_function(body):
    """Count `tools/ct` static leak classes in a C function body."""
    branches = len(re.findall(r"\b(?:if|switch)\s*\(|\?", body))
    div_mod = len(re.findall(r"(?<![*/])/(?![*/])|%", body))
    floats = len(re.findall(r"\b(?:float|double)\b", body))
    volatiles = len(re.findall(r"\bvolatile\b|\bg_bus_sink\b", body))
    # Table lookups excluding fixed-loop-index limb arrays (i, j, j - 1, literal digit)
    indexed = re.findall(r"\b([A-Za-z_]\w*)\s*\[\s*([^\]]+)\s*\]", body)
    dyn_tables = [
        f"{arr}[{idx.strip()}]"
        for arr, idx in indexed
        if idx.strip() not in {"0", "1", "2", "3", "4", "5", "i", "j", "j - 1"}
    ]
    return {
        "branches": branches,
        "div_mod": div_mod,
        "floats": floats,
        "volatiles": volatiles,
        "dyn_tables": dyn_tables,
    }


def ct_tools_timing_stat(times_a, times_b):
    """
    `tools/ct`-style robust timing statistic:
    - Interleaved samples are passed as paired arrays after local-median-of-16 detrending
      and 5% two-sided trimming (middle 90% mean Welch t, `tools/ct` 4.5 SE flag rule).
    """
    def trim90(xs):
        s = sorted(xs)
        k = max(1, len(s) // 20)
        return s[k:-k]

    return welch_t(trim90(times_a), trim90(times_b))


def run_part_d():
    print("\n[PART D] `tools/ct`-Style Static & Live Compiled Timing Constant-Time Audit")
    root = Path(__file__).resolve().parent.parent
    sqi_path = root / "experiments" / "sqisign_sp4_bench.c"
    cw_path = root / "hardware" / "cw_husky_cftvla_target.c"
    sqi_raw = sqi_path.read_text()
    cw_raw = cw_path.read_text()
    sqi_clean = strip_c_comments(sqi_raw)
    cw_clean = strip_c_comments(cw_raw)

    # --- D1: Static taint-class audit on sqisign_sp4_bench.c ---
    sqi_core_fns = [
        "fp_csub_p", "fp_add", "fp_sub", "fp_neg", "fp_mul",
        "fp2_add", "fp2_sub", "fp2_neg", "fp2_mul_i", "fp2_mul_neg_i",
        "fp2_mul", "fp2_sqr", "apply_H4", "apply_Hx", "apply_Hy", "theta_dbl_core",
    ]
    core_totals = {"branches": 0, "div_mod": 0, "floats": 0, "volatiles": 0, "dyn_tables": 0}
    for fn in sqi_core_fns:
        res = audit_c_function(extract_c_function_body(sqi_clean, fn))
        core_totals["branches"] += res["branches"]
        core_totals["div_mod"] += res["div_mod"]
        core_totals["floats"] += res["floats"]
        core_totals["volatiles"] += res["volatiles"]
        core_totals["dyn_tables"] += len(res["dyn_tables"])

    assert core_totals == {"branches": 0, "div_mod": 0, "floats": 0, "volatiles": 0, "dyn_tables": 0}, (
        f"Unexpected leak class in sqisign core: {core_totals}"
    )

    # Also audit the frame-randomizer harness in sqisign_sp4_bench.c
    sqi_mask_fns = ["apply_D1", "apply_D2", "apply_signs", "apply_frame_fwd", "apply_frame_inv"]
    mask_branches = sum(audit_c_function(extract_c_function_body(sqi_clean, fn))["branches"] for fn in sqi_mask_fns)
    run_mode_audit = audit_c_function(extract_c_function_body(sqi_clean, "run_mode"))
    assert mask_branches > 0 and run_mode_audit["div_mod"] >= 2  # r % 6 and r % 15

    print("  [D1a] sqisign_sp4_bench.c Static Audit (16 core secret-arithmetic functions):")
    print(f"    * Secret branches: 0 | Secret-indexed tables: 0 | Div/Mod: 0 | Float: 0 | Volatile sinks: 0 -> CORE CLEAN!")
    print(
        f"    * Advisory (ephemeral mask harness): {mask_branches} branches in apply_signs/frame_fwd/inv "
        f"+ {run_mode_audit['div_mod']} modulos (r%6, r%15) on random frame_id -> harden to branchless in prod!"
    )

    # --- D2: Static taint-class audit on cw_husky_cftvla_target.c ---
    cw_comb = audit_c_function(extract_c_function_body(cw_clean, "sample_comb_hw"))
    cw_pulse = audit_c_function(extract_c_function_body(cw_clean, "pulse_bus_hw"))
    cw_gadget = audit_c_function(extract_c_function_body(cw_clean, "run_gadget"))
    assert cw_comb["branches"] >= 8, "Expected secret_bit branch in sample_comb_hw"
    assert "HW_WORD[hw]" in cw_pulse["dyn_tables"], "Expected HW_WORD[hw] table lookup in pulse_bus_hw"
    assert cw_pulse["volatiles"] >= 5, "Expected intentional volatile g_bus_sink writes in pulse_bus_hw"
    assert cw_gadget["branches"] >= 5, "Expected mode/secret branches in run_gadget"

    print("  [D1b] cw_husky_cftvla_target.c Static Audit (Intentional Leakage Target):")
    print(
        f"    * sample_comb_hw: FLAGGED {cw_comb['branches']} branches (direct `if ((secret_bit & 1U) == 0U)`!)"
    )
    print(
        f"    * pulse_bus_hw:   FLAGGED secret-indexed table `{cw_pulse['dyn_tables'][0]}` + "
        f"{cw_pulse['volatiles']} volatile `g_bus_sink` bus-toggle writes!"
    )
    print(
        f"    * run_gadget:     FLAGGED {cw_gadget['branches']} branches (Mode 0/1/2 secret sinks; Mode 3 ignores secret_bit)."
    )

    # --- D3: Compile & run cw_husky_cftvla_target.c -DHOST_SIM self-test ---
    cw_exe = Path("/tmp/bridge55_cw_sim")
    try:
        subprocess.run(
            ["cc", "-O2", "-std=c99", "-DHOST_SIM", str(cw_path), "-o", str(cw_exe)],
            check=True,
        )
        cw_out = subprocess.check_output([str(cw_exe)], text=True).strip()
    finally:
        if cw_exe.exists():
            cw_exe.unlink()
    assert "HOST_SIM OK" in cw_out and "sums = 0, 384, 0, 2688, 0" in cw_out
    print(f"  [D2a] cw_husky_cftvla_target.c (-DHOST_SIM): {cw_out}")

    # --- D4: Live compiled C99 `tools/ct`-style timing harness ---
    # Extract the exact lines of sqisign_sp4_bench.c from P_LIMBS through theta_dbl_core
    idx_start = sqi_raw.index("static const uint64_t P_LIMBS")
    idx_end = sqi_raw.index("static inline uint32_t xorshift32")
    sqi_core_code = sqi_raw[idx_start:idx_end]

    harness_c = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

{sqi_core_code}

static volatile uint64_t g_sink = 0;

static uint64_t now_ns(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}}

static uint64_t splitmix64(uint64_t *st) {{
    uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}}

static void rand_fp(fp_t *a, uint64_t *st) {{
    a->v[0] = splitmix64(st);
    a->v[1] = splitmix64(st);
    a->v[2] = splitmix64(st);
    a->v[3] = splitmix64(st) & 0x03ffffffffffffffULL;
}}

static void rand_pt(theta_pt_t *p, uint64_t *st) {{
    rand_fp(&p->x.re, st); rand_fp(&p->x.im, st);
    rand_fp(&p->y.re, st); rand_fp(&p->y.im, st);
    rand_fp(&p->z.re, st); rand_fp(&p->z.im, st);
    rand_fp(&p->t.re, st); rand_fp(&p->t.im, st);
}}

/* Positive timing control (modeled on tools/ct/controls.c + cw_husky secret branch) */
static uint64_t planted_secret_branch(uint8_t secret_bit, uint64_t x) {{
    if (secret_bit & 1U) {{
        for (int i = 0; i < 64; i++) {{
            x = x * 6364136223846793005ULL + 1442695040888963407ULL;
        }}
    }}
    return x;
}}

int main(int argc, char **argv) {{
    uint64_t seed = (argc > 1) ? strtoull(argv[1], NULL, 10) : 20265501ULL;
    const int N = 1600; /* 800 class-0 (zeros/fixed) + 800 reference (random), interleaved */
    theta_pt_t dual_c = {{
        {{ {{{{1,0,0,0}}}}, {{{{0,0,0,0}}}} }},
        {{ {{{{41,3,1,0}}}}, {{{{19,7,2,0}}}} }},
        {{ {{{{53,5,2,0}}}}, {{{{23,9,1,0}}}} }},
        {{ {{{{67,7,3,0}}}}, {{{{29,11,3,0}}}} }}
    }};
    theta_pt_t prim_c = {{
        {{ {{{{1,0,0,0}}}}, {{{{0,0,0,0}}}} }},
        {{ {{{{71,2,4,0}}}}, {{{{31,5,1,0}}}} }},
        {{ {{{{83,4,1,0}}}}, {{{{37,8,2,0}}}} }},
        {{ {{{{97,6,2,0}}}}, {{{{43,3,1,0}}}} }}
    }};
    theta_pt_t zero_pt = {{0}};
    theta_pt_t cur, tmp;

    /* Warmup */
    for (int w = 0; w < 64; w++) {{
        rand_pt(&cur, &seed);
        theta_dbl_core(&cur, &cur, &dual_c, &prim_c);
        g_sink ^= cur.x.re.v[0];
    }}

    /* 1. Time sqisign theta_dbl_core (16 steps/call): Class 0 (all-zeros) vs Reference (random) */
    for (int i = 0; i < N; i++) {{
        int cls = (int)(splitmix64(&seed) & 1ULL);
        if (cls == 0) cur = zero_pt; else rand_pt(&cur, &seed);
        uint64_t t0 = now_ns();
        for (int s = 0; s < 16; s++) {{
            theta_dbl_core(&tmp, &cur, &dual_c, &prim_c);
            cur = tmp;
        }}
        uint64_t dt = now_ns() - t0;
        g_sink ^= cur.x.re.v[0];
        printf("SQI %d %llu\\n", cls, (unsigned long long)dt);
    }}

    /* 2. Time planted secret-branch control (tools/ct controls.c style) */
    for (int i = 0; i < N; i++) {{
        int cls = (int)(splitmix64(&seed) & 1ULL);
        uint64_t x = splitmix64(&seed);
        uint64_t t0 = now_ns();
        for (int s = 0; s < 16; s++) {{
            x = planted_secret_branch((uint8_t)cls, x);
        }}
        uint64_t dt = now_ns() - t0;
        g_sink ^= x;
        printf("CTL %d %llu\\n", cls, (unsigned long long)dt);
    }}
    return 0;
}}
"""
    src_tmp = Path("/tmp/bridge55_ct_timing.c")
    exe_tmp = Path("/tmp/bridge55_ct_timing")

    def run_timing_trial(seed_val):
        raw = subprocess.check_output([str(exe_tmp), str(seed_val)], text=True).splitlines()
        sqi_seq, ctl_seq = [], []
        for line in raw:
            tag, cls_s, dt_s = line.split()
            entry = (int(cls_s), float(dt_s))
            if tag == "SQI":
                sqi_seq.append(entry)
            else:
                ctl_seq.append(entry)

        def detrend_and_t(seq):
            # Subtract local median of 16 neighbors (`tools/ct` README methodology!)
            dts = [v for _, v in seq]
            a_vals, b_vals = [], []
            for idx, (cls, val) in enumerate(seq):
                lo = max(0, idx - 8)
                hi = min(len(dts), idx + 9)
                nbr = sorted(dts[lo:hi])
                med = nbr[len(nbr) // 2]
                adj = val - med
                if cls == 0:
                    a_vals.append(adj)
                else:
                    b_vals.append(adj)
            return ct_tools_timing_stat(a_vals, b_vals)

        return detrend_and_t(sqi_seq), detrend_and_t(ctl_seq)

    try:
        src_tmp.write_text(harness_c)
        subprocess.run(["cc", "-O2", "-std=c99", str(src_tmp), "-o", str(exe_tmp)], check=True)
        t_sqi, t_ctl = run_timing_trial(20265501)
        # Apply `tools/ct` 2-stage replication rule: if |t| > 4.5, replicate & stand only if > 3.5 same sign!
        sqi_verdict = "PASS"
        if abs(t_sqi) > 4.5:
            t_sqi_rep, _ = run_timing_trial(20265502)
            if abs(t_sqi_rep) > 3.5 and (t_sqi * t_sqi_rep > 0):
                sqi_verdict = "DIFFERS"
            else:
                t_sqi = t_sqi_rep
        ctl_verdict = "DIFFERS" if abs(t_ctl) > 4.5 else "PASS"
    finally:
        for f in (src_tmp, exe_tmp):
            if f.exists():
                f.unlink()

    print(f"  [D2b] Live `tools/ct`-Style Interleaved Timing Test (16-nbr median detrend + 90% trim):")
    print(f"    * sqisign_sp4_bench.c `theta_dbl_core` (zeros vs random): t = {t_sqi:+6.2f} -> VERDICT: {sqi_verdict}!")
    print(f"    * Planted secret-branch control (`controls.c` model):     t = {t_ctl:+6.2f} -> VERDICT: {ctl_verdict}!")

    assert sqi_verdict == "PASS", f"sqisign theta_dbl_core unexpectedly failed timing test: t={t_sqi}"
    assert ctl_verdict == "DIFFERS" and abs(t_ctl) > 10.0, f"Timing test missed planted control: t={t_ctl}"

    return {"t_sqi": t_sqi, "t_ctl": t_ctl, "mask_branches": mask_branches}


def main():
    print("=" * 94)
    print("BRIDGE 55: PRIME-FIELD SHAMIR LEAKAGE (`000096`), 5D CF-TVLA & `tools/ct` HARDWARE AUDIT")
    print("=" * 94)
    rng = random.Random(20265501)
    run_part_a(rng)
    run_part_b(rng)
    run_part_c(rng)
    run_part_d()
    print("\nALL BRIDGE 55 SHAMIR LEAKAGE, 5D CF-TVLA, AND `tools/ct` AUDIT ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
