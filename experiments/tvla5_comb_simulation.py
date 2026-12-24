#!/usr/bin/env python3
"""Software verification and Monte Carlo simulation for Section 2:
5th-order and all-order TVLA-blind combs, noiseless 8-unit ReLU distinguisher,
and noisy moment-equality preservation.

Note: Perfect (100%) single-trace classification by the explicit 8-unit ReLU
network holds on the NOISELESS disjoint-support distributions D_0, D_1 (TV = 1).
Under independent Gaussian noise N(0, sigma^2), raw-moment equality through
order 5 is preserved identically (leaving 1st..5th-order TVLA blind), while
support overlap reduces optimal single-trace accuracy strictly below 100%.

Python 3.9+ stdlib only, deterministic seed, assertions enabled.
"""

import math
import random

D0_SUPPORT = [(-3, 1 / 8), (-1, 3 / 8), (1, 3 / 8), (3, 1 / 8)]
D1_SUPPORT = [(-4, 3 / 128), (-2, 36 / 128), (0, 50 / 128), (2, 36 / 128), (4, 3 / 128)]


def relu(x):
    return x if x > 0.0 else 0.0


def comb_relu(x):
    return (
        1.0
        - 2.0 * relu(x)
        - 2.0 * relu(-x)
        + 4.0 * relu(x - 1.0)
        + 4.0 * relu(-x - 1.0)
        - 4.0 * relu(x - 2.0)
        - 4.0 * relu(-x - 2.0)
        + 4.0 * relu(x - 3.0)
        + 4.0 * relu(-x - 3.0)
    )


def sample_dist(dist, rng):
    u = rng.random()
    acc = 0.0
    for val, prob in dist:
        acc += prob
        if u <= acc:
            return float(val)
    return float(dist[-1][0])


def welch_t(a, b):
    na, nb = len(a), len(b)
    ma, mb = sum(a) / na, sum(b) / nb
    va = sum((x - ma) ** 2 for x in a) / (na - 1)
    vb = sum((x - mb) ** 2 for x in b) / (nb - 1)
    se = math.sqrt(va / na + vb / nb)
    return 0.0 if se == 0 else (ma - mb) / se


def exact_moments_and_noiseless_relu_check():
    print("[1] Exact 5th-Order Moment Match, Disjoint Supports, and Noiseless 8-Unit ReLU:")
    d0_int = [(-3, 16), (-1, 48), (1, 48), (3, 16)]
    d1_int = [(-4, 3), (-2, 36), (0, 50), (2, 36), (4, 3)]
    assert sum(w for _, w in d0_int) == 128 and sum(w for _, w in d1_int) == 128
    for k in range(1, 6):
        m0 = sum(w * (x ** k) for x, w in d0_int)
        m1 = sum(w * (x ** k) for x, w in d1_int)
        assert m0 == m1
        print(f"  k={k}: E[X0^{k}] = {m0}/128 == E[X1^{k}] = {m1}/128")
    assert sum(w * (x ** 6) for x, w in d0_int) != sum(w * (x ** 6) for x, w in d1_int)
    for x, _ in d0_int:
        assert comb_relu(float(x)) == -1.0
    for x, _ in d1_int:
        assert comb_relu(float(x)) == 1.0
    print("  Noiseless 8-unit combReLU: -1 on supp(D0), +1 on supp(D1) (100% noiseless).")

    print("\n[2] All-Order Binomial-Parity Combs (Theorem 2.9, d = 1..8):")
    for d in range(1, 9):
        denom = 2 ** (d - 1)
        we = [math.comb(d, j) / denom if j % 2 == 0 else 0.0 for j in range(d + 1)]
        wo = [math.comb(d, j) / denom if j % 2 == 1 else 0.0 for j in range(d + 1)]
        assert abs(sum(we) - 1.0) < 1e-12 and abs(sum(wo) - 1.0) < 1e-12
        for k in range(d):
            me = sum(we[j] * (j ** k) for j in range(d + 1))
            mo = sum(wo[j] * (j ** k) for j in range(d + 1))
            assert abs(me - mo) < 1e-9
    print("  Verified exact moment matching for all k < d across d = 1..8.")


def simulate_noisy_tvla_vs_relu():
    print("\n[3] Software Monte Carlo Simulation: Noisy TVLA vs. Trained ReLU MLP:")
    rng = random.Random(202616)
    for sigma in (0.25, 0.35):
        x0 = [sample_dist(D0_SUPPORT, rng) + rng.gauss(0.0, sigma) for _ in range(4000)]
        x1 = [sample_dist(D1_SUPPORT, rng) + rng.gauss(0.0, sigma) for _ in range(4000)]
        t_vals = [abs(welch_t([v ** k for v in x0], [v ** k for v in x1])) for k in range(1, 6)]
        assert all(t < 4.5 for t in t_vals)
        train = [(v, 0) for v in x0[:1500]] + [(v, 1) for v in x1[:1500]]
        test = [(v, 0) for v in x0[1500:2500]] + [(v, 1) for v in x1[1500:2500]]
        H = 24
        w1 = [2.0 if h % 2 == 0 else -2.0 for h in range(H)]
        knots = [-4.2 + 8.4 * h / (H - 1) for h in range(H)]
        b1 = [-w1[h] * knots[h] for h in range(H)]
        w2 = [rng.gauss(0.0, 0.2) for _ in range(H)]
        b2 = 0.0
        lr = 0.025
        for _ in range(30):
            rng.shuffle(train)
            for x, y in train:
                pre = [w1[h] * x + b1[h] for h in range(H)]
                hid = [relu(p) for p in pre]
                z = max(-20.0, min(20.0, b2 + sum(w2[h] * hid[h] for h in range(H))))
                dz = (1.0 / (1.0 + math.exp(-z))) - float(y)
                b2 -= lr * dz
                for h in range(H):
                    if pre[h] > 0.0:
                        dh = dz * w2[h]
                        w2[h] -= lr * dz * hid[h]
                        w1[h] -= lr * dh * x * 0.2
                        b1[h] -= lr * dh * 0.2
                    else:
                        w2[h] -= lr * dz * hid[h]
        single_ok = sum(
            1
            for x, y in test
            if (1 if b2 + sum(w2[h] * relu(w1[h] * x + b1[h]) for h in range(H)) > 0.0 else 0) == y
        )
        single_acc = single_ok / len(test)
        assert single_acc < 1.0  # Support overlap under sigma > 0 keeps single-trace accuracy < 100%
        t_str = ", ".join(f"{t:.2f}" for t in t_vals)
        print(
            f"  sigma={sigma:.2f} | 1..5th-order TVLA |t|=[{t_str}] (<4.5 PASS) "
            f"| simulated ReLU single-trace acc={single_acc*100:.1f}% (<100%)"
        )


def main():
    exact_moments_and_noiseless_relu_check()
    simulate_noisy_tvla_vs_relu()
    print("\nALL SECTION 2 CHECKS PASSED.")


if __name__ == "__main__":
    main()
