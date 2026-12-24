module

public import CFTVLAShamir.CFTVLACertification
public import CFTVLAShamir.DFTParseval

@[expose] public section

/-!
# Spectral All-Classifier Accuracy Ceiling (`CFTVLAShamir.SpectralCeiling`)

Combines the Bayes/all-classifier total variation ceiling, discrete Cauchy–Schwarz (`L¹`–`L²`),
and the exact DFT Parseval identity (`dft_parseval_exact`) to bound every randomized classifier's
balanced accuracy directly by the full DFT spectral energy `√(∑ ω, ‖dft N p ω - dft N q ω‖²)`,
while proving the DC component `ω = 0` vanishes identically.
-/

namespace CFTVLAShamir

open scoped BigOperators

private lemma dft_zero_eq_sum (N : ℕ) (hN : 0 < N) (f : Fin N → ℝ) :
    dft N f ⟨0, hN⟩ = ((∑ x : Fin N, f x : ℝ) : ℂ) := by
  unfold dft
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp

private lemma dft_sub (N : ℕ) (p q : Fin N → ℝ) (ω : Fin N) :
    dft N (fun x => p x - q x) ω = dft N p ω - dft N q ω := by
  unfold dft
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  ring

/-- **Theorem 2 (CF-TVLA Spectral All-Classifier Accuracy Ceiling):**
For EVERY `N > 0`, EVERY pair of normalized distributions `p, q : Fin N → ℝ`, and EVERY
randomized classifier `c : Fin N → [0, 1]`:
1. The DC spectral component vanishes identically: `dft N p ⟨0, hN⟩ - dft N q ⟨0, hN⟩ = 0`;
2. Balanced accuracy is unconditionally upper-bounded by the DFT spectral energy:
   `(1 / 2) ∑ i, (p i * (1 - c i) + q i * c i) ≤ 1 / 2 + (1 / 4) * √(∑ ω, ‖dft N p ω - dft N q ω‖²)`. -/
theorem cf_tvla_spectral_all_classifier_ceiling
    (N : ℕ) (hN : 0 < N) (p q c : Fin N → ℝ)
    (hp : ∑ i : Fin N, p i = 1)
    (hq : ∑ i : Fin N, q i = 1)
    (hc : ∀ i : Fin N, 0 ≤ c i ∧ c i ≤ 1) :
    dft N p ⟨0, hN⟩ - dft N q ⟨0, hN⟩ = 0 ∧
    (1 / 2 : ℝ) * ∑ i : Fin N, (p i * (1 - c i) + q i * c i) ≤
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.sqrt (∑ ω : Fin N, ‖dft N p ω - dft N q ω‖ ^ 2) := by
  constructor
  · rw [dft_zero_eq_sum N hN p, dft_zero_eq_sum N hN q, hp, hq, sub_self]
  · have hbayes := CFTVLAShamir.CFTVLACertification.bayes_optimal_accuracy_le_half_plus_half_tv p q c hp hq hc
    have hcs := CFTVLAShamir.CFTVLACertification.plancherel_l1_le_sqrt_n_l2 (fun x => p x - q x)
    have hparseval := dft_parseval_exact N hN (fun x => p x - q x)
    simp_rw [dft_sub] at hparseval
    have hsq : (∑ i : Fin N, |p i - q i|) ^ 2 ≤ ∑ ω : Fin N, ‖dft N p ω - dft N q ω‖ ^ 2 := by
      rw [hparseval]
      exact hcs
    have hsqrt : ∑ i : Fin N, |p i - q i| ≤ Real.sqrt (∑ ω : Fin N, ‖dft N p ω - dft N q ω‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith

end CFTVLAShamir

end
