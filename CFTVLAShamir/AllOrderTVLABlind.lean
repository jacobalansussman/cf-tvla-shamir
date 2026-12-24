module

public import CFTVLAShamir.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# General All-Order TVLA-Blind Binomial Comb & Gaussian-Smoothed CF Separation

Constructs for EVERY order `d ≥ 1` the explicit disjoint-support binomial-parity probability
distributions `wEven d` and `wOdd d` on `Fin (d + 1)`, proves that ALL moments of order `k < d`
match identically (all-order TVLA blindness), and proves exact maximal characteristic-function
separation `2` at `ω = π` together with exact positive Gaussian-smoothed separation
`2 * exp(-(σ² π² / 2))` for every `σ > 0`.
-/

namespace CFTVLAShamir

open scoped BigOperators

private lemma alt_choose_pow_sum_eq_zero :
    ∀ (d k : ℕ), k < d →
      ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * (j : ℝ) ^ k = 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    omega
  | succ d ih =>
    intro k hk
    have hpascal :
        ∑ j ∈ Finset.range (d + 2), (-1 : ℝ) ^ j * (Nat.choose (d + 1) j : ℝ) * (j : ℝ) ^ k =
        ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
          ((j : ℝ) ^ k - ((j + 1 : ℕ) : ℝ) ^ k) := by
      rw [Finset.sum_range_succ']
      have hsplit :
          ∑ j ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (d + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ k =
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose d (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ k) -
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * ((j + 1 : ℕ) : ℝ) ^ k) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      rw [hsplit]
      have hshift :
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose d (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ k) +
          (-1 : ℝ) ^ 0 * (Nat.choose (d + 1) 0 : ℝ) * ((0 : ℕ) : ℝ) ^ k =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * (j : ℝ) ^ k := by
        have h0 : Nat.choose (d + 1) 0 = Nat.choose d 0 := by simp
        rw [h0, ← Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * (j : ℝ) ^ k)]
        rw [Finset.sum_range_succ]
        simp
      linarith [show
        (∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * (j : ℝ) ^ k) -
        (∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * ((j + 1 : ℕ) : ℝ) ^ k) =
        ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
          ((j : ℝ) ^ k - ((j + 1 : ℕ) : ℝ) ^ k) by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring]
    rw [hpascal]
    cases k with
    | zero =>
      simp
    | succ m =>
      have hdiff : ∀ j : ℕ,
          (j : ℝ) ^ (m + 1) - ((j + 1 : ℕ) : ℝ) ^ (m + 1) =
          -∑ r ∈ Finset.range (m + 1), (Nat.choose (m + 1) r : ℝ) * (j : ℝ) ^ r := by
        intro j
        have hbin : ((j + 1 : ℕ) : ℝ) ^ (m + 1) =
            ∑ r ∈ Finset.range (m + 2), (j : ℝ) ^ r * (1 : ℝ) ^ (m + 1 - r) * (Nat.choose (m + 1) r : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, add_pow]
        rw [hbin, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        have hcomm :
            ∑ r ∈ Finset.range (m + 1), (j : ℝ) ^ r * (Nat.choose (m + 1) r : ℝ) =
            ∑ r ∈ Finset.range (m + 1), (Nat.choose (m + 1) r : ℝ) * (j : ℝ) ^ r := by
          apply Finset.sum_congr rfl
          intro r _
          ring
        linarith
      simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero :
          ∑ r ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (d + 1),
              (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * ((Nat.choose (m + 1) r : ℝ) * (j : ℝ) ^ r) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hrlt : r < d := by
          have := Finset.mem_range.mp hr
          omega
        have hpull :
            ∑ j ∈ Finset.range (d + 1),
              (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * ((Nat.choose (m + 1) r : ℝ) * (j : ℝ) ^ r) =
            (Nat.choose (m + 1) r : ℝ) *
              ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * (j : ℝ) ^ r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hpull, ih r hrlt, mul_zero]
      rw [hzero, neg_zero]

private lemma wEven_sub_wOdd (d : ℕ) (j : Fin (d + 1)) :
    wEven d j - wOdd d j = (-1 : ℝ) ^ j.val * (Nat.choose d j.val : ℝ) / (2 : ℝ) ^ (d - 1) := by
  unfold wEven wOdd
  rcases Nat.even_or_odd j.val with he | ho
  · have hno : ¬Odd j.val := Nat.not_odd_iff_even.mpr he
    simp only [he, hno, ↓reduceIte, sub_zero, he.neg_one_pow, one_mul]
  · have hne : ¬Even j.val := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ho, ↓reduceIte, zero_sub, ho.neg_one_pow]
    ring

private lemma wEven_add_wOdd (d : ℕ) (j : Fin (d + 1)) :
    wEven d j + wOdd d j = (Nat.choose d j.val : ℝ) / (2 : ℝ) ^ (d - 1) := by
  unfold wEven wOdd
  rcases Nat.even_or_odd j.val with he | ho
  · have hno : ¬Odd j.val := Nat.not_odd_iff_even.mpr he
    simp only [he, hno, ↓reduceIte, add_zero]
  · have hne : ¬Even j.val := Nat.not_even_iff_odd.mpr ho
    simp only [hne, ho, ↓reduceIte, zero_add]

private lemma sum_wEven_sub_wOdd_pow (d : ℕ) (k : ℕ) (hk : k < d) :
    ∑ j : Fin (d + 1), (wEven d j - wOdd d j) * (j.val : ℝ) ^ k = 0 := by
  simp_rw [wEven_sub_wOdd, Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) / (2 : ℝ) ^ (d - 1) * (j : ℝ) ^ k)]
  have hpull :
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) / (2 : ℝ) ^ (d - 1) * (j : ℝ) ^ k =
      (∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * (j : ℝ) ^ k) /
        (2 : ℝ) ^ (d - 1) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hpull, alt_choose_pow_sum_eq_zero d k hk, zero_div]

private lemma sum_wEven_eq_one (d : ℕ) (hd : 1 ≤ d) :
    ∑ j : Fin (d + 1), wEven d j = 1 ∧ ∑ j : Fin (d + 1), wOdd d j = 1 := by
  have hdiff : ∑ j : Fin (d + 1), wEven d j - ∑ j : Fin (d + 1), wOdd d j = 0 := by
    rw [← Finset.sum_sub_distrib]
    have h0 := sum_wEven_sub_wOdd_pow d 0 (by omega)
    simpa using h0
  have hadd : ∑ j : Fin (d + 1), wEven d j + ∑ j : Fin (d + 1), wOdd d j = 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [wEven_add_wOdd, Fin.sum_univ_eq_sum_range
      (fun j => (Nat.choose d j : ℝ) / (2 : ℝ) ^ (d - 1))]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum : (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ)) = (2 : ℝ) ^ d := by
      exact_mod_cast Nat.sum_range_choose d
    rw [hsum]
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    have hne : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hpow, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hne]
  constructor <;> linarith

/-- **Theorem 3 (All-Order TVLA-Blindness & Exact Gaussian-Smoothed CF Separation):**
For EVERY order `d ≥ 1` and EVERY noise standard deviation `σ > 0`:
1. `wEven d` and `wOdd d` are genuine probability distributions on `Fin (d + 1)`;
2. ALL raw moments of order `k < d` match identically;
3. At `ω = π`, the noiseless characteristic functions achieve exact maximal separation `2`;
4. Under independent Gaussian noise `N(0, σ²)`, the smoothed characteristic functions have exact
   separation `2 * exp(-(σ² π² / 2)) > 0`. -/
theorem all_order_tvla_blind_cf_gaussian_separated
    (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ((∀ j : Fin (d + 1), 0 ≤ wEven d j) ∧ ∑ j : Fin (d + 1), wEven d j = 1) ∧
    ((∀ j : Fin (d + 1), 0 ≤ wOdd d j) ∧ ∑ j : Fin (d + 1), wOdd d j = 1) ∧
    (∀ k : ℕ, k < d →
      ∑ j : Fin (d + 1), wEven d j * (j.val : ℝ) ^ k =
      ∑ j : Fin (d + 1), wOdd d j * (j.val : ℝ) ^ k) ∧
    ‖cfDiscrete d (wEven d) Real.pi - cfDiscrete d (wOdd d) Real.pi‖ = 2 ∧
    (‖cfGaussianSmoothed d (wEven d) σ Real.pi - cfGaussianSmoothed d (wOdd d) σ Real.pi‖ =
      2 * Real.exp (-(σ ^ 2 * Real.pi ^ 2 / 2)) ∧
     0 < ‖cfGaussianSmoothed d (wEven d) σ Real.pi - cfGaussianSmoothed d (wOdd d) σ Real.pi‖) := by
  have _ := hσ
  have hsum := sum_wEven_eq_one d hd
  have hnnEven : ∀ j : Fin (d + 1), 0 ≤ wEven d j := by
    intro j
    unfold wEven
    split_ifs
    · positivity
    · exact le_rfl
  have hnnOdd : ∀ j : Fin (d + 1), 0 ≤ wOdd d j := by
    intro j
    unfold wOdd
    split_ifs
    · positivity
    · exact le_rfl
  have hmoments : ∀ k : ℕ, k < d →
      ∑ j : Fin (d + 1), wEven d j * (j.val : ℝ) ^ k =
      ∑ j : Fin (d + 1), wOdd d j * (j.val : ℝ) ^ k := by
    intro k hk
    have h0 := sum_wEven_sub_wOdd_pow d k hk
    have hsub :
        ∑ j : Fin (d + 1), wEven d j * (j.val : ℝ) ^ k -
        ∑ j : Fin (d + 1), wOdd d j * (j.val : ℝ) ^ k = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa [sub_mul] using h0
    linarith
  have hexpPi : ∀ j : ℕ, Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ)) = (-1 : ℂ) ^ j := by
    intro j
    rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) = (j : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  have hcfEven : cfDiscrete d (wEven d) Real.pi = 1 := by
    unfold cfDiscrete
    have hterm : ∀ j : Fin (d + 1),
        (wEven d j : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (j.val : ℂ)) = (wEven d j : ℂ) := by
      intro j
      rw [hexpPi]
      unfold wEven
      split_ifs with he
      · rw [he.neg_one_pow, mul_one]
      · simp
    simp_rw [hterm, ← Complex.ofReal_sum, hsum.1, Complex.ofReal_one]
  have hcfOdd : cfDiscrete d (wOdd d) Real.pi = -1 := by
    unfold cfDiscrete
    have hterm : ∀ j : Fin (d + 1),
        (wOdd d j : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (j.val : ℂ)) = -(wOdd d j : ℂ) := by
      intro j
      rw [hexpPi]
      unfold wOdd
      split_ifs with ho
      · rw [ho.neg_one_pow, mul_neg, mul_one]
      · simp
    simp_rw [hterm, Finset.sum_neg_distrib, ← Complex.ofReal_sum, hsum.2, Complex.ofReal_one]
  have hcfDiff : cfDiscrete d (wEven d) Real.pi - cfDiscrete d (wOdd d) Real.pi = (2 : ℂ) := by
    rw [hcfEven, hcfOdd]
    norm_num
  have hnormDiff : ‖cfDiscrete d (wEven d) Real.pi - cfDiscrete d (wOdd d) Real.pi‖ = 2 := by
    rw [hcfDiff]
    norm_num
  have hgaussNorm :
      ‖cfGaussianSmoothed d (wEven d) σ Real.pi - cfGaussianSmoothed d (wOdd d) σ Real.pi‖ =
        2 * Real.exp (-(σ ^ 2 * Real.pi ^ 2 / 2)) := by
    unfold cfGaussianSmoothed
    rw [← sub_mul, hcfDiff, ← Complex.ofReal_neg, ← Complex.ofReal_exp, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    norm_num
  refine ⟨⟨hnnEven, hsum.1⟩, ⟨hnnOdd, hsum.2⟩, hmoments, hnormDiff, hgaussNorm, ?_⟩
  rw [hgaussNorm]
  exact mul_pos two_pos (Real.exp_pos _)

end CFTVLAShamir

end
