# CF-TVLA: Breaking 5th-Order TVLA and Prime-Field Shamir Quadratic Leakage with a Machine-Verified All-Classifier Accuracy Ceiling

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `CFTVLAShamir`)

## Headline Challenge Theorems (Zero Custom Definitions)
- `CFTVLAShamir.bayes_optimal_accuracy_le_half_plus_half_tv`
- `CFTVLAShamir.plancherel_l1_le_sqrt_n_l2`
- `CFTVLAShamir.cf_tvla_comb_pi_exact_separation`
- `CFTVLAShamir.gaussian_cf_damping_preserves_tv_ordering`
- `CFTVLAShamir.shamir_t3_linear_lagrange_exact`
- `CFTVLAShamir.shamir_t3_n5_quadratic_relation_exact`
- `CFTVLAShamir.half_circle_decay_upper_bound_064`
- `CFTVLAShamir.quadratic_vs_linear_threshold_dichotomy`

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

All library modules compile with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]` or empty), and pass fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`. The only `sorry` occurrences live exclusively in `Challenge.lean` per the Palomar Comparator interface.

## License
Apache-2.0
