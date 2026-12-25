# Characteristic-Function Leakage Assessment (CF-TVLA): All-Order Moment-Matched Counterexamples, a Machine-Verified Spectral Accuracy Ceiling, and Prime-Field Shamir Quadratic Leakage

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `CFTVLAShamir`)

## Headline Challenge Theorems
- `CFTVLAShamir.dft_parseval_exact` (`CFTVLAShamir/DFTParseval.lean`): Exact $N$-point DFT Parseval identity $\sum_{\omega} \|\widehat{f}(\omega)\|^2 = N \sum_{x} f(x)^2$ via `Complex.exp`.
- `CFTVLAShamir.cf_tvla_spectral_all_classifier_ceiling` (`CFTVLAShamir/SpectralCeiling.lean`): Vanishing DC spectral difference and population-level universal all-classifier balanced-accuracy ceiling $\frac12 + \frac14 \sqrt{\sum_\omega \|\widehat{p}(\omega) - \widehat{q}(\omega)\|^2}$ on finite discrete domains.
- `CFTVLAShamir.all_order_tvla_blind_cf_gaussian_separated` (`CFTVLAShamir/AllOrderTVLABlind.lean`): General all-order ($d \ge 1$) disjoint-support binomial-parity probability distributions matching all raw moments $k < d$, with exact noiseless CF separation $2$ at $\omega = \pi$ and exact positive Gaussian-smoothed separation $2 e^{-\sigma^2\pi^2/2}$ for every $\sigma > 0$.
- `CFTVLAShamir.shamir_quadratic_leakage_sharp_threshold` (`CFTVLAShamir/ShamirQuadraticThreshold.lean`): Self-contained formalization of the classical Shamir multiplicativity / quadratic-reconstruction threshold $2t - 1 \le n$ ($n \ge 2t_{\mathrm{priv}} + 1$ with privacy threshold $t_{\mathrm{priv}} = t - 1$; Cramer, Damgård, and Maurer 2000; Käsper, Nikov, and Nikova, ICITS 2007, §1.2) over arbitrary fields $K$ of $\operatorname{char}(K) \ne 2$.

Shared mathematical definitions (`dft`, `wEven`, `wOdd`, `cfDiscrete`, `cfGaussianSmoothed`) live in `CFTVLAShamir/Defs.lean` and match verbatim with `Challenge.lean`. Four companion modules (`MomentLeakageAmbiguity`, `MomentAttackBypass`, `CFTVLACertification`, `ShamirPrimeLeakageCFTVLA`) additionally verify fiber-cardinality bounds, the explicit 5th-order comb with an 8-unit ReLU distinguisher, binomial moment convolution invariance, and concrete $t = 3$ ring identities.

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

`scripts/verify.sh` verifies:
1. Clean build of `CFTVLAShamir`, `Challenge`, and `Compare` (where `Compare.lean` runs `#print axioms` on the four headline theorems, verifying dependence on a subset of `[propext, Classical.choice, Quot.sound]`, and serves as the entry module for fresh kernel replay).
2. Zero-cheat scan across all library modules (excluding `Challenge.lean`, where the specification `sorry` stubs live).
3. Strict compilation of every library module under `-DautoImplicit=false -DwarningAsError=true`.
4. Exact structural `Expr` equality of all 5 shared definitions and 4 headline theorems between `Challenge` and `CFTVLAShamir`.
5. Fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`.

## License
Apache-2.0
