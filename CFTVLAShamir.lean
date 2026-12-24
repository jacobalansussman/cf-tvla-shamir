module

public import CFTVLAShamir.MomentLeakageAmbiguity
public import CFTVLAShamir.MomentAttackBypass
public import CFTVLAShamir.CFTVLACertification
public import CFTVLAShamir.ShamirPrimeLeakageCFTVLA
public import CFTVLAShamir.Defs
public import CFTVLAShamir.DFTParseval
public import CFTVLAShamir.SpectralCeiling
public import CFTVLAShamir.AllOrderTVLABlind
public import CFTVLAShamir.ShamirQuadraticThreshold

@[expose] public section

/-!
# CFTVLAShamir — Root Module

Re-exports the four headline Palomar Challenge theorems and helper definitions:
- `CFTVLAShamir.dft`, `CFTVLAShamir.dft_parseval_exact`
- `CFTVLAShamir.cf_tvla_spectral_all_classifier_ceiling`
- `CFTVLAShamir.wEven`, `CFTVLAShamir.wOdd`, `CFTVLAShamir.cfDiscrete`,
  `CFTVLAShamir.cfGaussianSmoothed`, `CFTVLAShamir.all_order_tvla_blind_cf_gaussian_separated`
- `CFTVLAShamir.shamir_quadratic_leakage_sharp_threshold`

together with the companion library modules covering fiber-cardinality bounds, the explicit
5th-order TVLA-blind comb and 8-unit ReLU distinguisher, binomial moment convolution invariance,
and concrete small-hardware Shamir share identities.
-/

end
