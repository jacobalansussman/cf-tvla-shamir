module

public import CFTVLAShamir.MomentLeakageAmbiguity
public import CFTVLAShamir.MomentAttackBypass
public import CFTVLAShamir.CFTVLACertification
public import CFTVLAShamir.ShamirPrimeLeakageCFTVLA

@[expose] public section

namespace CFTVLAShamir

open scoped BigOperators

theorem bayes_optimal_accuracy_le_half_plus_half_tv
    {n : ℕ} (p q c : Fin n → ℝ)
    (hp : ∑ i : Fin n, p i = 1)
    (hq : ∑ i : Fin n, q i = 1)
    (hc : ∀ i : Fin n, 0 ≤ c i ∧ c i ≤ 1) :
    (1 / 2 : ℝ) * ∑ i : Fin n, (p i * (1 - c i) + q i * c i) ≤
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * ∑ i : Fin n, |p i - q i| :=
  PQCATG.CFTVLACertification.bayes_optimal_accuracy_le_half_plus_half_tv p q c hp hq hc

theorem plancherel_l1_le_sqrt_n_l2 {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, |f i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 :=
  PQCATG.CFTVLACertification.plancherel_l1_le_sqrt_n_l2 f

theorem cf_tvla_comb_pi_exact_separation
    (we0 we1 we2 wo0 wo1 wo2 wo3 : ℝ)
    (he : we0 + we1 + we2 = 1)
    (ho : wo0 + wo1 + wo2 + wo3 = 1) :
    (we0 * (1 : ℝ) + we1 * 1 + we2 * 1 = 1) ∧
    (wo0 * (-1 : ℝ) + wo1 * (-1) + wo2 * (-1) + wo3 * (-1) = -1) ∧
    |(we0 * 1 + we1 * 1 + we2 * 1) - (wo0 * (-1) + wo1 * (-1) + wo2 * (-1) + wo3 * (-1))| = 2 :=
  PQCATG.CFTVLACertification.cf_tvla_comb_pi_exact_separation we0 we1 we2 wo0 wo1 wo2 wo3 he ho

theorem gaussian_cf_damping_preserves_tv_ordering
    (phi0 phi1 d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    |d * phi0 - d * phi1| = d * |phi0 - phi1| ∧
    |d * phi0 - d * phi1| ≤ |phi0 - phi1| ∧
    (phi0 ≠ phi1 → 0 < |d * phi0 - d * phi1|) :=
  PQCATG.CFTVLACertification.gaussian_cf_damping_preserves_tv_ordering phi0 phi1 d hd0 hd1

theorem shamir_t3_linear_lagrange_exact {R : Type*} [CommRing R] (s u v : R) :
    3 * (s + u * 1 + v * 1 ^ 2) - 3 * (s + u * 2 + v * 2 ^ 2) +
      (s + u * 3 + v * 3 ^ 2) = s :=
  PQCATG.ShamirPrimeLeakageCFTVLA.shamir_t3_linear_lagrange_exact s u v

theorem shamir_t3_n5_quadratic_relation_exact {R : Type*} [CommRing R] (s u v : R) :
    5 * (s + u * 1 + v * 1 ^ 2) ^ 2 -
    10 * (s + u * 2 + v * 2 ^ 2) ^ 2 +
    10 * (s + u * 3 + v * 3 ^ 2) ^ 2 -
    5 * (s + u * 4 + v * 4 ^ 2) ^ 2 +
    (s + u * 5 + v * 5 ^ 2) ^ 2 = s ^ 2 :=
  PQCATG.ShamirPrimeLeakageCFTVLA.shamir_t3_n5_quadratic_relation_exact s u v

theorem half_circle_decay_upper_bound_064 (t : ℕ) :
    ((2 : ℚ) / (31415 / 10000) < 64 / 100) ∧
    (0 < ((64 : ℚ) / 100) ^ t) ∧
    (((64 : ℚ) / 100) ^ (t + 1) < ((64 : ℚ) / 100) ^ t) ∧
    (((64 : ℚ) / 100) ^ 5 < 11 / 100) :=
  PQCATG.ShamirPrimeLeakageCFTVLA.half_circle_decay_upper_bound_064 t

theorem quadratic_vs_linear_threshold_dichotomy (t n : ℕ) :
    (2 * t - 1 ≤ n ↔ t ≤ (n + 1) / 2) ∧
    (2 * t - 1 ≤ n ↔ 2 * t ≤ n + 1) ∧
    ((n + 1) / 2 < t ↔ n < 2 * t - 1) :=
  PQCATG.ShamirPrimeLeakageCFTVLA.quadratic_vs_linear_threshold_dichotomy t n

end CFTVLAShamir

end
