module

public import CFTVLAShamir

@[expose] public section

/-!
# Foundation Audit and Fresh Kernel Replay Entry Point (`Compare`)

Prints the logical foundation dependencies of the four headline Challenge theorems in
`CFTVLAShamir` and serves as the target module for `lake env leanchecker --verbose --fresh Compare`.
Structural `Expr` equality against `Challenge.lean` is checked separately by `scripts/verify.sh`.
-/

#print axioms CFTVLAShamir.dft_parseval_exact
#print axioms CFTVLAShamir.cf_tvla_spectral_all_classifier_ceiling
#print axioms CFTVLAShamir.all_order_tvla_blind_cf_gaussian_separated
#print axioms CFTVLAShamir.shamir_quadratic_leakage_sharp_threshold

end
