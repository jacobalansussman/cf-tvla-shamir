module

public import CFTVLAShamir.Defs
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discrete Fourier Transform and Exact Parseval Identity (`CFTVLAShamir.DFTParseval`)

Defines the `N`-point Discrete Fourier Transform `CFTVLAShamir.dft` on `Fin N → ℝ` via
`Complex.exp` and proves the exact Parseval identity:
`∑ ω : Fin N, ‖dft N f ω‖ ^ 2 = (N : ℝ) * ∑ x : Fin N, (f x) ^ 2`.
-/

namespace CFTVLAShamir

open scoped BigOperators

private lemma dft_orthogonality (N : ℕ) (hN : 0 < N) (x y : Fin N) :
    ∑ ω : Fin N,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ)) =
    if x = y then (N : ℂ) else 0 := by
  set ζ : ℂ :=
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((y.val : ℂ) - (x.val : ℂ)) / (N : ℂ)))
  have hterm : ∀ ω : Fin N,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ)) =
      ζ ^ ω.val := by
    intro ω
    rw [← Complex.exp_add, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  split_ifs with hxy
  · subst hxy
    have hζ : ζ = 1 := by
      simp [ζ]
    simp [hζ]
  · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hpow : ζ ^ N = 1 := by
      rw [← Complex.exp_natCast_mul]
      have hexp :
          (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((y.val : ℂ) - (x.val : ℂ)) / (N : ℂ))) =
          (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I ((y.val : ℤ) - (x.val : ℤ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdiv : ((y.val : ℂ) - (x.val : ℂ)) / (N : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * (Real.pi : ℂ) * Complex.I) * (((y.val : ℂ) - (x.val : ℂ)) / (N : ℂ))
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
      have hmul : (y.val : ℂ) - (x.val : ℂ) = (k : ℂ) * (N : ℂ) := by
        calc (y.val : ℂ) - (x.val : ℂ)
            = (((y.val : ℂ) - (x.val : ℂ)) / (N : ℂ)) * (N : ℂ) := by field_simp [hN0]
          _ = (k : ℂ) * (N : ℂ) := by rw [hdiv]
      have hintC : (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
        push_cast
        exact hmul
      have hint : (y.val : ℤ) - (x.val : ℤ) = k * (N : ℤ) := Int.cast_injective hintC
      have hxlt : (x.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr x.isLt
      have hylt : (y.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr y.isLt
      have hx0 : (0 : ℤ) ≤ (x.val : ℤ) := Int.natCast_nonneg _
      have hy0 : (0 : ℤ) ≤ (y.val : ℤ) := Int.natCast_nonneg _
      have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hklt | hkzero | hkgt
        · have : k ≤ -1 := by omega
          nlinarith
        · exact hkzero
        · have : 1 ≤ k := by omega
          nlinarith
      rw [hk0, zero_mul] at hint
      have hval : x.val = y.val := by omega
      exact hxy (Fin.ext hval)
    rw [geom_sum_eq hζ_ne, hpow, sub_self, zero_div]

private lemma star_dft (N : ℕ) (f : Fin N → ℝ) (ω : Fin N) :
    starRingEnd ℂ (dft N f ω) =
      ∑ y : Fin N, (f y : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ)) := by
  unfold dft
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [map_neg, map_div₀, map_mul, map_mul, map_mul, map_natCast, map_natCast,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- **Theorem 1 (Exact Discrete Fourier Transform Parseval Identity):**
For every `N > 0` and every signal `f : Fin N → ℝ`,
`∑ ω : Fin N, ‖dft N f ω‖ ^ 2 = (N : ℝ) * ∑ x : Fin N, (f x) ^ 2`. -/
theorem dft_parseval_exact (N : ℕ) (hN : 0 < N) (f : Fin N → ℝ) :
    ∑ ω : Fin N, ‖dft N f ω‖ ^ 2 = (N : ℝ) * ∑ x : Fin N, (f x) ^ 2 := by
  apply Complex.ofReal_inj.mp
  have hlhs : ((∑ ω : Fin N, ‖dft N f ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ ω : Fin N, dft N f ω * starRingEnd ℂ (dft N f ω) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [hlhs]
  have hexpand :
      ∑ ω : Fin N, dft N f ω * starRingEnd ℂ (dft N f ω) =
      ∑ x : Fin N, ∑ y : Fin N, ((f x : ℂ) * (f y : ℂ)) *
        ∑ ω : Fin N,
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ)) := by
    calc ∑ ω : Fin N, dft N f ω * starRingEnd ℂ (dft N f ω)
        = ∑ ω : Fin N, ∑ x : Fin N, ∑ y : Fin N,
            ((f x : ℂ) * (f y : ℂ)) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ))) := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [star_dft, dft, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = ∑ x : Fin N, ∑ ω : Fin N, ∑ y : Fin N,
            ((f x : ℂ) * (f y : ℂ)) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ))) := by
          rw [Finset.sum_comm]
      _ = ∑ x : Fin N, ∑ y : Fin N, ∑ ω : Fin N,
            ((f x : ℂ) * (f y : ℂ)) *
            (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ))) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
      _ = ∑ x : Fin N, ∑ y : Fin N, ((f x : ℂ) * (f y : ℂ)) *
            ∑ ω : Fin N,
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y.val * ω.val : ℕ) : ℂ) / (N : ℂ)) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [← Finset.mul_sum]
  rw [hexpand]
  simp_rw [dft_orthogonality N hN, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end CFTVLAShamir

end
