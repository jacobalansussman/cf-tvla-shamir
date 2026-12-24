module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp Necessary and Sufficient Shamir Quadratic-Leakage Threshold

Proves over EVERY field `K` of characteristic `≠ 2`, EVERY `t, n ≥ 1`, and EVERY injective
evaluation-point vector `α : Fin n → K` of nonzero points that a universal quadratic share
reconstruction identity `∑ i, lam i * (P.eval (α i)) ^ 2 = (P.eval 0) ^ 2` for all sharing
polynomials `P` with `P.natDegree < t` exists IF AND ONLY IF `2 * t - 1 ≤ n`.
-/

namespace CFTVLAShamir

open scoped BigOperators

/-- **Theorem 4 (Exact Necessary & Sufficient Shamir `(t, n)` Quadratic-Leakage Threshold):**
Over any field `K` with `2 ≠ 0`, for any `t ≥ 1`, `n ≥ 1`, and any injective nonzero evaluation
points `α : Fin n → K`, there exist recombination weights `lam : Fin n → K` recovering
`(P.eval 0) ^ 2` linearly from the squared shares `(P.eval (α i)) ^ 2` for every Shamir
polynomial `P` of degree `< t` if and only if `2 * t - 1 ≤ n`. -/
theorem shamir_quadratic_leakage_sharp_threshold
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (t n : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (α : Fin n → K) (hinj : Function.Injective α) (hnz : ∀ i : Fin n, α i ≠ 0) :
    (∃ lam : Fin n → K, ∀ P : Polynomial K, P.natDegree < t →
      ∑ i : Fin n, lam i * (P.eval (α i)) ^ 2 = (P.eval 0) ^ 2) ↔
    2 * t - 1 ≤ n := by
  constructor
  · rintro ⟨lam, hlam⟩
    by_contra hnot
    have hlt : n < 2 * t - 1 := Nat.lt_of_not_le hnot
    have ht2 : 2 ≤ t := by omega
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < t - 1)
    let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => t - 1 ≤ i.val)
    have hAcard : A.card < t := by
      have hle : A.card ≤ (Finset.range (t - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin n => i.val) ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ hij
          exact Fin.ext hij
      rw [Finset.card_range] at hle
      omega
    have hBcard : B.card < t := by
      have hle : B.card ≤ (Finset.range (t - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin n => i.val - (t - 1)) ?_ ?_
        · intro i hi
          have hge : t - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          have hi_lt : i.val < n := i.isLt
          dsimp only
          exact Finset.mem_range.mpr (by omega)
        · intro i hi j hj hij
          have hige : t - 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          have hjge : t - 1 ≤ j.val := (Finset.mem_filter.mp hj).2
          dsimp only at hij
          exact Fin.ext (by omega)
      rw [Finset.card_range] at hle
      omega
    let PA : Polynomial K := ∏ i ∈ A, (Polynomial.X - Polynomial.C (α i))
    let PB : Polynomial K := ∏ i ∈ B, (Polynomial.X - Polynomial.C (α i))
    have hPAdeg : PA.natDegree < t := by
      dsimp only [PA]
      have hle := Polynomial.natDegree_prod_le A (fun i => Polynomial.X - Polynomial.C (α i))
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hle
      omega
    have hPBdeg : PB.natDegree < t := by
      dsimp only [PB]
      have hle := Polynomial.natDegree_prod_le B (fun i => Polynomial.X - Polynomial.C (α i))
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hle
      omega
    have hABdeg : (PA + PB).natDegree < t := by
      have hle := Polynomial.natDegree_add_le PA PB
      omega
    have h1 := hlam (PA + PB) hABdeg
    have hPA := hlam PA hPAdeg
    have hPB := hlam PB hPBdeg
    have hcross :
        (2 : K) * ∑ i : Fin n, lam i * (PA.eval (α i) * PB.eval (α i)) =
        (2 : K) * (PA.eval 0 * PB.eval 0) := by
      have hlhs :
          ∑ i : Fin n, lam i * ((PA + PB).eval (α i)) ^ 2 -
          ∑ i : Fin n, lam i * (PA.eval (α i)) ^ 2 -
          ∑ i : Fin n, lam i * (PB.eval (α i)) ^ 2 =
          (2 : K) * ∑ i : Fin n, lam i * (PA.eval (α i) * PB.eval (α i)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Polynomial.eval_add]
        ring
      have hrhs :
          ((PA + PB).eval 0) ^ 2 - (PA.eval 0) ^ 2 - (PB.eval 0) ^ 2 =
          (2 : K) * (PA.eval 0 * PB.eval 0) := by
        rw [Polynomial.eval_add]
        ring
      rw [← hlhs, h1, hPA, hPB, hrhs]
    have hvanish : ∑ i : Fin n, lam i * (PA.eval (α i) * PB.eval (α i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.val < t - 1
      · have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hzero : PA.eval (α i) = 0 := by
          dsimp [PA]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hmem (by simp)
        rw [hzero, zero_mul, mul_zero]
      · have hmem : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        have hzero : PB.eval (α i) = 0 := by
          dsimp [PB]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hmem (by simp)
        rw [hzero, mul_zero, mul_zero]
    rw [hvanish, mul_zero] at hcross
    have hPA0 : PA.eval 0 ≠ 0 := by
      dsimp [PA]
      rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simp [hnz i]
    have hPB0 : PB.eval 0 ≠ 0 := by
      dsimp [PB]
      rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simp [hnz i]
    have hne : (2 : K) * (PA.eval 0 * PB.eval 0) ≠ 0 :=
      mul_ne_zero h2 (mul_ne_zero hPA0 hPB0)
    exact hne hcross.symm
  · intro hle
    have _ := hn
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < 2 * t - 1)
    have hScard : S.card = 2 * t - 1 := by
      have hbij : S.card = (Finset.range (2 * t - 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ hij
          exact Fin.ext hij
        · intro k hk
          have hklt : k < 2 * t - 1 := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    refine ⟨fun i => if i ∈ S then (Lagrange.basis S α i).eval 0 else 0, ?_⟩
    intro P hP
    have hdeg : (P ^ 2).degree < (S.card : WithBot ℕ) := by
      by_cases hP0 : P = 0
      · subst hP0
        simp
      · have hP2ne : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0
        rw [Polynomial.degree_eq_natDegree hP2ne]
        have hnd : (P ^ 2).natDegree < S.card := by
          have hpow := Polynomial.natDegree_pow_le (p := P) (n := 2)
          omega
        exact Nat.cast_lt.mpr hnd
    have hinterp := Lagrange.eq_interpolate (f := P ^ 2) (v := α) (s := S) hinj.injOn hdeg
    have heval := congrArg (Polynomial.eval 0) hinterp
    rw [Polynomial.eval_pow] at heval
    rw [heval]
    have hlhs :
        ∑ i : Fin n, (if i ∈ S then (Lagrange.basis S α i).eval 0 else 0) * (P.eval (α i)) ^ 2 =
        ∑ i ∈ S, (Lagrange.basis S α i).eval 0 * (P.eval (α i)) ^ 2 := by
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [hlhs]
    change ∑ i ∈ S, (Lagrange.basis S α i).eval 0 * (P.eval (α i)) ^ 2 =
      Polynomial.evalRingHom 0 (∑ i ∈ S, Polynomial.C ((P ^ 2).eval (α i)) * Lagrange.basis S α i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (Lagrange.basis S α i).eval 0 * (P.eval (α i)) ^ 2 =
      Polynomial.eval 0 (Polynomial.C ((P ^ 2).eval (α i)) * Lagrange.basis S α i)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, mul_comm]

end CFTVLAShamir

end
