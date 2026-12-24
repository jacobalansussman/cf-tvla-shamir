module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit Symmetric 5th-Order TVLA-Blind Comb, Noiseless ReLU Distinguisher, and Moment Convolution

Formalizes the concrete 5th-order TVLA counterexample of Section 2.3:
1. `tvla5_bypass_exact_moments_match`: `D₀` on `{-3, -1, 1, 3}` and `D₁` on `{-4, -2, 0, 2, 4}`
   are normalized distributions matching all raw moments `k = 0..5` and separating at `k = 6`.
2. `tvla5_bypass_disjoint_supports_tv_one`: `supp(D₀) ∩ supp(D₁) = ∅` (`TV = 1`).
3. `tvla5_bypass_relu_piecewise_perfect`: an explicit 8-unit one-hidden-layer ReLU network
   separates every point of `D₀` (`-1`) from every point of `D₁` (`+1`) in the noiseless model.
4. `additive_noise_preserves_matched_moments` & `tvla5_bypass_survives_arbitrary_noise`: binomial
   convolution preserves raw-moment equality through order `M` (in particular order `5`) under any
   independent additive noise with finite moments through order `M`.
-/

namespace CFTVLAShamir.MomentAttackBypass

open scoped BigOperators

/-- Integer-scaled `k`-th raw moment (multiplied by `128`) of `D₀` on `{-3, -1, 1, 3}`. -/
def momentD0 (k : ℕ) : ℤ :=
  16 * (-3 : ℤ) ^ k + 48 * (-1 : ℤ) ^ k + 48 * (1 : ℤ) ^ k + 16 * (3 : ℤ) ^ k

/-- Integer-scaled `k`-th raw moment (multiplied by `128`) of `D₁` on `{-4, -2, 0, 2, 4}`. -/
def momentD1 (k : ℕ) : ℤ :=
  3 * (-4 : ℤ) ^ k + 36 * (-2 : ℤ) ^ k + 50 * (0 : ℤ) ^ k + 36 * (2 : ℤ) ^ k + 3 * (4 : ℤ) ^ k

/-- Exact 0th- through 5th-order raw-moment equality for `D₀` and `D₁`, with first split at `k = 6`. -/
theorem tvla5_bypass_exact_moments_match :
    (momentD0 0 = 128 ∧ momentD1 0 = 128) ∧
    (∀ k : ℕ, k ≤ 5 → momentD0 k = momentD1 k) ∧
    momentD0 6 ≠ momentD1 6 := by
  refine ⟨by decide, ?_, by decide⟩
  intro k hk
  interval_cases k <;> decide

/-- Disjoint supports of `D₀` (odd integers) and `D₁` (even integers), yielding `TV(D₀, D₁) = 1`. -/
theorem tvla5_bypass_disjoint_supports_tv_one :
    ∀ x : ℤ, x ∈ ({-3, -1, 1, 3} : Finset ℤ) →
      x ∉ ({-4, -2, 0, 2, 4} : Finset ℤ) := by
  decide

/-- Standard ReLU activation `max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Explicit 1-hidden-layer ReLU neural distinguisher (symmetric comb with 8 ReLU units)
separating `D₀ = {±1, ±3}` (`< 0`) from `D₁ = {0, ±2, ±4}` (`> 0`). -/
def combReLU (x : ℝ) : ℝ :=
  1 - 2 * relu x - 2 * relu (-x)
    + 4 * relu (x - 1) + 4 * relu (-x - 1)
    - 4 * relu (x - 2) - 4 * relu (-x - 2)
    + 4 * relu (x - 3) + 4 * relu (-x - 3)

/-- Explicit 8-unit ReLU separation on the noiseless disjoint-support comb:
`combReLU` evaluates to `-1` on every point of `supp(D₀)` and `+1` on every point of `supp(D₁)`. -/
theorem tvla5_bypass_relu_piecewise_perfect :
    (combReLU (-3) = -1 ∧ combReLU (-1) = -1 ∧ combReLU 1 = -1 ∧ combReLU 3 = -1) ∧
    (combReLU (-4) = 1 ∧ combReLU (-2) = 1 ∧ combReLU 0 = 1 ∧ combReLU 2 = 1 ∧ combReLU 4 = 1) := by
  unfold combReLU relu
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

/-- Convolved `k`-th raw moment `E[(X + η)^k] = ∑_{j=0}^k C(k, j) · m_X(j) · m_η(k - j)`
for any independent additive noise sequence `m_η : ℕ → R`. -/
def convolvedMoment {R : Type*} [CommRing R] (mX mNoise : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : R) * mX j * mNoise (k - j)

/-- Binomial convolution preserves matched raw moments through order `M` over any commutative ring. -/
theorem additive_noise_preserves_matched_moments
    {R : Type*} [CommRing R] (m0 m1 mNoise : ℕ → R) (M : ℕ)
    (hmatch : ∀ j ≤ M, m0 j = m1 j) :
    ∀ k ≤ M, convolvedMoment m0 mNoise k = convolvedMoment m1 mNoise k := by
  intro k hk
  unfold convolvedMoment
  apply Finset.sum_congr rfl
  intro j hj
  have hj_le : j ≤ M := by
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    omega
  rw [hmatch j hj_le]

/-- Instantiation of binomial moment-convolution invariance to `D₀` and `D₁` through order `5`. -/
theorem tvla5_bypass_survives_arbitrary_noise (mNoise : ℕ → ℝ) :
    ∀ k ≤ 5,
      convolvedMoment (fun j => (momentD0 j : ℝ) / 128) mNoise k =
      convolvedMoment (fun j => (momentD1 j : ℝ) / 128) mNoise k := by
  apply additive_noise_preserves_matched_moments
  intro j hj
  have h := tvla5_bypass_exact_moments_match.2.1 j hj
  rw [h]

end CFTVLAShamir.MomentAttackBypass

end
