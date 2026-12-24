module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concrete Prime-Field Shamir Ring Identities and Arithmetic Bounds

Formalizes the concrete small-hardware Shamir identities and arithmetic bounds of Section 4.2:
1. `shamir_t3_linear_lagrange_exact`: exact `t = 3` linear Lagrange identity over any `CommRing R`.
2. `shamir_t3_n5_quadratic_relation_exact`: exact 5-party quadratic share identity over any `CommRing R`.
3. `half_circle_decay_upper_bound_064`: rational decay ceiling `(2 / 3.1415) < 64 / 100` and
   strict geometric decay of `(64 / 100)^t`.
4. `quadratic_vs_linear_threshold_dichotomy`: `ℕ`-arithmetic equivalence `2t - 1 ≤ n ↔ t ≤ (n + 1)/2`.
-/

namespace CFTVLAShamir.ShamirPrimeLeakageCFTVLA

/-- Exact `t = 3` linear Lagrange reconstruction identity over any commutative ring `R`. -/
theorem shamir_t3_linear_lagrange_exact {R : Type*} [CommRing R] (s u v : R) :
    3 * (s + u * 1 + v * 1 ^ 2) - 3 * (s + u * 2 + v * 2 ^ 2) +
      (s + u * 3 + v * 3 ^ 2) = s := by
  ring

/-- Exact 5-party quadratic share identity for `t = 3, n = 5` over any commutative ring `R`. -/
theorem shamir_t3_n5_quadratic_relation_exact {R : Type*} [CommRing R] (s u v : R) :
    5 * (s + u * 1 + v * 1 ^ 2) ^ 2 -
    10 * (s + u * 2 + v * 2 ^ 2) ^ 2 +
    10 * (s + u * 3 + v * 3 ^ 2) ^ 2 -
    5 * (s + u * 4 + v * 4 ^ 2) ^ 2 +
    (s + u * 5 + v * 5 ^ 2) ^ 2 = s ^ 2 := by
  ring

/-- Exact rational `(64/100)^t` decay ceiling dominating `(2/π)^t` for all `t : ℕ`. -/
theorem half_circle_decay_upper_bound_064 (t : ℕ) :
    ((2 : ℚ) / (31415 / 10000) < 64 / 100) ∧
    (0 < ((64 : ℚ) / 100) ^ t) ∧
    (((64 : ℚ) / 100) ^ (t + 1) < ((64 : ℚ) / 100) ^ t) ∧
    (((64 : ℚ) / 100) ^ 5 < 11 / 100) := by
  have hbase : (2 : ℚ) / (31415 / 10000) < 64 / 100 := by norm_num
  have h5 : ((64 : ℚ) / 100) ^ 5 < 11 / 100 := by norm_num
  have hpos : 0 < ((64 : ℚ) / 100) ^ t := by
    induction t with
    | zero => norm_num
    | succ _ ih =>
      rw [pow_succ]
      linarith
  have hdec : ((64 : ℚ) / 100) ^ (t + 1) < ((64 : ℚ) / 100) ^ t := by
    rw [pow_succ]
    linarith
  exact ⟨hbase, hpos, hdec, h5⟩

/-- Arithmetic equivalence on `ℕ` between `2t - 1 ≤ n`, `t ≤ (n + 1) / 2`, and `2t ≤ n + 1`. -/
theorem quadratic_vs_linear_threshold_dichotomy (t n : ℕ) :
    (2 * t - 1 ≤ n ↔ t ≤ (n + 1) / 2) ∧
    (2 * t - 1 ≤ n ↔ 2 * t ≤ n + 1) ∧
    ((n + 1) / 2 < t ↔ n < 2 * t - 1) := by
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end CFTVLAShamir.ShamirPrimeLeakageCFTVLA

end
