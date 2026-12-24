module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Shared Mathematical Definitions (`CFTVLAShamir.Defs`)

Defines the five mathematical primitives shared verbatim with `Challenge.lean`:
- `CFTVLAShamir.dft`: `N`-point Discrete Fourier Transform on `Fin N → ℝ`.
- `CFTVLAShamir.wEven`, `CFTVLAShamir.wOdd`: even- and odd-parity binomial weights on `Fin (d + 1)`.
- `CFTVLAShamir.cfDiscrete`: continuous-frequency characteristic function on `Fin (d + 1)`.
- `CFTVLAShamir.cfGaussianSmoothed`: Gaussian-smoothed characteristic function under `N(0, σ²)`.
-/

namespace CFTVLAShamir

open scoped BigOperators

/-- The `N`-point Discrete Fourier Transform of a real signal `f : Fin N → ℝ`. -/
noncomputable def dft (N : ℕ) (f : Fin N → ℝ) (ω : Fin N) : ℂ :=
  ∑ x : Fin N, (f x : ℂ) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((x.val * ω.val : ℕ) : ℂ) / (N : ℂ)))

/-- Even-parity binomial probability weights on `Fin (d + 1)`. -/
noncomputable def wEven (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  if Even j.val then (Nat.choose d j.val : ℝ) / (2 : ℝ) ^ (d - 1) else 0

/-- Odd-parity binomial probability weights on `Fin (d + 1)`. -/
noncomputable def wOdd (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  if Odd j.val then (Nat.choose d j.val : ℝ) / (2 : ℝ) ^ (d - 1) else 0

/-- Continuous-frequency characteristic function of a discrete weight vector on `Fin (d + 1)`. -/
noncomputable def cfDiscrete (d : ℕ) (w : Fin (d + 1) → ℝ) (ω : ℝ) : ℂ :=
  ∑ j : Fin (d + 1), (w j : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (j.val : ℂ))

/-- Gaussian-smoothed characteristic function under independent `N(0, σ²)` additive noise. -/
noncomputable def cfGaussianSmoothed (d : ℕ) (w : Fin (d + 1) → ℝ) (σ ω : ℝ) : ℂ :=
  cfDiscrete d w ω * Complex.exp (-((σ ^ 2 * ω ^ 2 / 2 : ℝ) : ℂ))

end CFTVLAShamir

end
