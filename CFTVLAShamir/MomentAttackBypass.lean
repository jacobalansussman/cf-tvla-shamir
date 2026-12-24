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
# Bridge 16 (Side-Channel Track B): Exact 5th-Order TVLA Bypass (`TV = 1.0`) & ReLU Neural Distinguisher

Formalizes a devastating counterexample against higher-order TVLA hardware certification:

1. **Exact 5th-Order Moment Matching with Disjoint Supports (`tvla5_bypass_exact_moments_match`):**
   - `D₀` (key = 0): odd integers `{-3, -1, +1, +3}` with probabilities `(16, 48, 48, 16) / 128`,
   - `D₁` (key = 1): even integers `{-4, -2, 0, +2, +4}` with probabilities `(3, 36, 50, 36, 3) / 128`.
   ALL FIVE raw moments `k = 1, 2, 3, 4, 5` match identically (`0, 3, 0, 21, 0`), so 1st-
   through 5th-order TVLA equal `0` forever — yet `supp(D₀) ∩ supp(D₁) = ∅` (`TV = 1.000`!).
2. **Explicit 1-Hidden-Layer ReLU Network Achieves 100% Single-Trace Recovery (`tvla5_bypass_relu_piecewise_perfect`):**
   Constructs an explicit piecewise-linear ReLU network `f : ℝ → ℝ` separating every point
   of `D₀` (`f < 0`) from every point of `D₁` (`f > 0`) on a single trace!
3. **Convolution Invariance Under Arbitrary Independent Thermal Noise (`additive_noise_preserves_matched_moments`):**
   Proves that convolving `D₀` and `D₁` with ANY independent additive noise `η` (e.g. Gaussian
   thermal noise `N(0, σ²)`) preserves ALL FIVE matched moments `E[(X₀ + η)^k] = E[(X₁ + η)^k]`
   for `k = 0..5`!
-/

namespace PQCATG.MomentAttackBypass

open scoped BigOperators

/-- Integer-scaled `k`-th raw moment (multiplied by `128`) of `D₀` on `{-3, -1, 1, 3}`. -/
def momentD0 (k : ℕ) : ℤ :=
  16 * (-3 : ℤ) ^ k + 48 * (-1 : ℤ) ^ k + 48 * (1 : ℤ) ^ k + 16 * (3 : ℤ) ^ k

/-- Integer-scaled `k`-th raw moment (multiplied by `128`) of `D₁` on `{-4, -2, 0, 2, 4}`. -/
def momentD1 (k : ℕ) : ℤ :=
  3 * (-4 : ℤ) ^ k + 36 * (-2 : ℤ) ^ k + 50 * (0 : ℤ) ^ k + 36 * (2 : ℤ) ^ k + 3 * (4 : ℤ) ^ k

/-- **Theorem 16.1 (Exact 1st- Through 5th-Order TVLA Moment Equality & 6th-Order Split):**
`D₀` and `D₁` are valid probability distributions (`moment 0 = 128`) with IDENTICAL
moments for ALL orders `k = 0, 1, 2, 3, 4, 5` (`128, 0, 384, 0, 2688, 0`) and first
separation only at order `k = 6` (`23424 ≠ 29184`). -/
theorem tvla5_bypass_exact_moments_match :
    (momentD0 0 = 128 ∧ momentD1 0 = 128) ∧
    (∀ k : ℕ, k ≤ 5 → momentD0 k = momentD1 k) ∧
    momentD0 6 ≠ momentD1 6 := by
  refine ⟨by decide, ?_, by decide⟩
  intro k hk
  interval_cases k <;> decide

/-- **Theorem 16.2 (Disjoint Supports ⇒ Total Variation Distance `= 1.000`):**
Every outcome of `D₀` is odd while every outcome of `D₁` is even, so `supp(D₀)` and
`supp(D₁)` are strictly disjoint (allowing 100% single-trace key recovery!). -/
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

/-- **Theorem 16.3 (Explicit 8-Neuron ReLU Network Achieves 100% Single-Trace Key Recovery):**
Even though 1st–5th-order TVLA all vanish identically, the explicit 1-hidden-layer ReLU
network `combReLU` evaluates to `-1 < 0` on EVERY point of `D₀` and `+1 > 0` on EVERY
point of `D₁`! -/
theorem tvla5_bypass_relu_piecewise_perfect :
    (combReLU (-3) = -1 ∧ combReLU (-1) = -1 ∧ combReLU 1 = -1 ∧ combReLU 3 = -1) ∧
    (combReLU (-4) = 1 ∧ combReLU (-2) = 1 ∧ combReLU 0 = 1 ∧ combReLU 2 = 1 ∧ combReLU 4 = 1) := by
  unfold combReLU relu
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

/-- Convolved `k`-th raw moment `E[(X + η)^k] = ∑_{j=0}^k C(k, j) · m_X(j) · m_η(k - j)`
for any independent additive noise sequence `m_η : ℕ → R`. -/
def convolvedMoment {R : Type*} [CommRing R] (mX mNoise : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : R) * mX j * mNoise (k - j)

/-- **Theorem 16.4 (Arbitrary Independent Additive Noise Preserves All Matched Moments):**
If two distributions `X₀, X₁` have identical raw moments `m₀(j) = m₁(j)` for all `j ≤ M`,
then after adding ANY independent noise `η` (Gaussian thermal noise, uniform jitter, etc.),
ALL convolved moments `E[(X₀ + η)^k] = E[(X₁ + η)^k]` STILL match identically for every `k ≤ M`! -/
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

/-- **Theorem 16.5 (5th-Order TVLA Blindness of `D₀` vs `D₁` Survives Arbitrary Thermal Noise):**
Instantiates Theorem 16.4 to `D₀` and `D₁`: for ANY independent noise moments `mNoise : ℕ → ℝ`,
all five noisy moments `k = 1..5` remain identically equal! -/
theorem tvla5_bypass_survives_arbitrary_noise (mNoise : ℕ → ℝ) :
    ∀ k ≤ 5,
      convolvedMoment (fun j => (momentD0 j : ℝ) / 128) mNoise k =
      convolvedMoment (fun j => (momentD1 j : ℝ) / 128) mNoise k := by
  apply additive_noise_preserves_matched_moments
  intro j hj
  have h := tvla5_bypass_exact_moments_match.2.1 j hj
  rw [h]

end PQCATG.MomentAttackBypass

end
