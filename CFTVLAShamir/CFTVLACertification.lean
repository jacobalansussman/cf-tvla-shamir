module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Characteristic-Function Certification Foundations (`CFTVLAShamir.CFTVLACertification`)

Formalizes the foundational inequalities and separation identities of Section 3:
1. `bayes_optimal_accuracy_le_half_plus_half_tv`: universal Bayes / all-classifier accuracy
   ceiling `(1/2) ∑ i, (p i * (1 - c i) + q i * c i) ≤ 1/2 + (1/4) ∑ i, |p i - q i|`.
2. `cf_tvla_comb_pi_exact_separation`: exact `ω = π` separation `2` on even vs. odd weights.
3. `cf_tvla_2d_xor_exact_separation`: exact `ω = (π/2, π/2)` separation `2` on 2D dual-rail XOR.
4. `gaussian_cf_damping_preserves_tv_ordering`: monotone positive damping by `d ∈ (0, 1]`.
5. `plancherel_l1_le_sqrt_n_l2`: discrete Cauchy–Schwarz `L¹`–`L²` bound `(∑ |f_i|)² ≤ n ∑ f_i²`.
-/

namespace CFTVLAShamir.CFTVLACertification

open scoped BigOperators

/-- Universal Bayes / all-classifier accuracy ceiling via total variation on `Fin n`. -/
theorem bayes_optimal_accuracy_le_half_plus_half_tv
    {n : ℕ} (p q c : Fin n → ℝ)
    (hp : ∑ i : Fin n, p i = 1)
    (hq : ∑ i : Fin n, q i = 1)
    (hc : ∀ i : Fin n, 0 ≤ c i ∧ c i ≤ 1) :
    (1 / 2 : ℝ) * ∑ i : Fin n, (p i * (1 - c i) + q i * c i) ≤
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * ∑ i : Fin n, |p i - q i| := by
  have hpt : ∀ i : Fin n,
      p i * (1 - c i) + q i * c i ≤ (p i + q i) / 2 + |p i - q i| / 2 := by
    intro i
    have ⟨hc0, hc1⟩ := hc i
    have hid :
        2 * (p i * (1 - c i) + q i * c i) - (p i + q i) = (q i - p i) * (2 * c i - 1) := by
      ring
    have habs : (q i - p i) * (2 * c i - 1) ≤ |p i - q i| := by
      rcases le_total (p i) (q i) with hle | hle
      · have hdiff : 0 ≤ q i - p i := sub_nonneg.mpr hle
        have h1 : (q i - p i) * (2 * c i - 1) ≤ (q i - p i) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hdiff
        have hab : |p i - q i| = q i - p i := by
          rw [abs_sub_comm, abs_of_nonneg hdiff]
        linarith
      · have hdiff : 0 ≤ p i - q i := sub_nonneg.mpr hle
        have h1 : (p i - q i) * (1 - 2 * c i) ≤ (p i - q i) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hdiff
        have hab : |p i - q i| = p i - q i := abs_of_nonneg hdiff
        have hmul : (q i - p i) * (2 * c i - 1) = (p i - q i) * (1 - 2 * c i) := by ring
        linarith
    linarith
  have hsum :
      ∑ i : Fin n, (p i * (1 - c i) + q i * c i) ≤
        ∑ i : Fin n, ((p i + q i) / 2 + |p i - q i| / 2) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hrhs :
      ∑ i : Fin n, ((p i + q i) / 2 + |p i - q i| / 2) =
        1 + (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i| := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, (p i + q i) / 2 = 1 := by
      have : ∑ i : Fin n, (p i + q i) / 2 = (1 / 2 : ℝ) * (∑ i : Fin n, p i + ∑ i : Fin n, q i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [this, hp, hq]
      norm_num
    have h2 : ∑ i : Fin n, |p i - q i| / 2 = (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, h2]
  linarith

/-- Exact `ω = π` characteristic-function separation `2` for normalized even- vs. odd-support weights. -/
theorem cf_tvla_comb_pi_exact_separation
    (we0 we1 we2 wo0 wo1 wo2 wo3 : ℝ)
    (he : we0 + we1 + we2 = 1)
    (ho : wo0 + wo1 + wo2 + wo3 = 1) :
    (we0 * (1 : ℝ) + we1 * 1 + we2 * 1 = 1) ∧
    (wo0 * (-1 : ℝ) + wo1 * (-1) + wo2 * (-1) + wo3 * (-1) = -1) ∧
    |(we0 * 1 + we1 * 1 + we2 * 1) - (wo0 * (-1) + wo1 * (-1) + wo2 * (-1) + wo3 * (-1))| = 2 := by
  have h1 : we0 * (1 : ℝ) + we1 * 1 + we2 * 1 = 1 := by linarith
  have h2 : wo0 * (-1 : ℝ) + wo1 * (-1) + wo2 * (-1) + wo3 * (-1) = -1 := by linarith
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Exact 2D `ω = (π/2, π/2)` character separation `2` on the dual-rail XOR checkerboard. -/
theorem cf_tvla_2d_xor_exact_separation :
    let reProd : ℝ → ℝ → ℝ := fun x1 x2 => 0 * 0 - x1 * x2
    let imProd : ℝ → ℝ → ℝ := fun x1 x2 => 0 * x2 + x1 * 0
    ((reProd (-1) 1 + reProd 1 (-1)) / 2 = 1) ∧
    ((reProd (-1) (-1) + reProd 1 1) / 2 = -1) ∧
    (imProd (-1) 1 = 0 ∧ imProd 1 (-1) = 0 ∧ imProd (-1) (-1) = 0 ∧ imProd 1 1 = 0) ∧
    |((reProd (-1) 1 + reProd 1 (-1)) / 2) - ((reProd (-1) (-1) + reProd 1 1) / 2)| = 2 := by
  norm_num

/-- Positive damping law: multiplication by `d ∈ (0, 1]` scales `|φ₀ - φ₁|` by `d` and preserves
strict positivity whenever `φ₀ ≠ φ₁`. -/
theorem gaussian_cf_damping_preserves_tv_ordering
    (phi0 phi1 d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    |d * phi0 - d * phi1| = d * |phi0 - phi1| ∧
    |d * phi0 - d * phi1| ≤ |phi0 - phi1| ∧
    (phi0 ≠ phi1 → 0 < |d * phi0 - d * phi1|) := by
  have heq : |d * phi0 - d * phi1| = d * |phi0 - phi1| := by
    rw [show d * phi0 - d * phi1 = d * (phi0 - phi1) by ring, abs_mul, abs_of_pos hd0]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hnn : 0 ≤ |phi0 - phi1| := abs_nonneg _
    nlinarith
  · intro hne
    rw [heq]
    exact mul_pos hd0 (abs_pos.mpr (sub_ne_zero.mpr hne))

/-- Discrete Cauchy–Schwarz `L¹`–`L²` inequality: `(∑ i, |f i|)² ≤ n * ∑ i, (f i)²`. -/
theorem plancherel_l1_le_sqrt_n_l2 {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, |f i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|f i| - |f j|) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n, (|f i| - |f j|) ^ 2 =
        2 * ((n : ℝ) * ∑ i : Fin n, (f i) ^ 2 - (∑ i : Fin n, |f i|) ^ 2) := by
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, (|f i| - |f j|) ^ 2 =
          (n : ℝ) * (f i) ^ 2 - 2 * |f i| * (∑ j : Fin n, |f j|) + ∑ j : Fin n, (f j) ^ 2 := by
      intro i
      have hterm : ∀ j : Fin n,
          (|f i| - |f j|) ^ 2 = (f i) ^ 2 - 2 * |f i| * |f j| + (f j) ^ 2 := by
        intro j
        have h1 : |f i| ^ 2 = (f i) ^ 2 := sq_abs (f i)
        have h2 : |f j| ^ 2 = (f j) ^ 2 := sq_abs (f j)
        linarith [show (|f i| - |f j|) ^ 2 = |f i| ^ 2 - 2 * |f i| * |f j| + |f j| ^ 2 by ring]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ x : Fin n, 2 * |f x| = 2 * ∑ x : Fin n, |f x| := by rw [← Finset.mul_sum]
    rw [h2]
    ring
  linarith

end CFTVLAShamir.CFTVLACertification

end
