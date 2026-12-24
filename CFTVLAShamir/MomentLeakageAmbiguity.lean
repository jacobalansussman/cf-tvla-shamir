module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Side-Channel Moment-Order Blindness & Exact Supplementary Storage (`MomentLeakageAmbiguity`)

Machine-verifies `What-must-survive.pdf` (Propositions 1–2 & §1/§3) applied to side-channel
leakage certification (low-order TVLA / collision-moment summaries vs. worst-case top-`k`
guessing advantage and Rényi-∞ min-entropy).

## Verified Theorems
1. **`supplementary_storage_pigeonhole_lb`** (Proposition 1 — Exact Supplementary Storage LB):
   If an encoder stores a label `enc x : Fin L` alongside retained summary `A x` and a decoder
   `dec (A x) (enc x) = B x` recovers task `B` losslessly on all `x`, then for EVERY fiber `a`,
   the number of distinct `B`-signatures in `{x | A x = a}` is at most `L`.
2. **`fiber_card_composition_le`** (Proposition 2 — Successive Tasks):
   `fiberCard A C a ≤ fiberCard A B a * M` whenever every `B`-fiber has at most `M` `C`-signatures.
3. **`fiber_card_prod_eq`** (Proposition 2 — Independent Copies):
   On Cartesian products `X × Y`, `fiberCard (A × A') (B × B') (a, a') = fiberCard A B a * fiberCard A' B' a'`.
4. **`moment3_blindness_top2_separation`** (`What-must-survive` §1):
   The 8-outcome distributions `P = (48,46,37,36,28,27,18,16)/256` and
   `Q = (48,45,40,34,30,24,19,16)/256` have IDENTICAL 1st, 2nd, and 3rd moments (`256, 9178, 356800`),
   yet strictly different top-2 guessing probability (`94 ≠ 93`) and 4th moment!
5. **`moment3_blindness_min_entropy_separation`** (PTE-3 Min-Entropy Separation):
   The 4-outcome distributions `P' = (12, 8, 5, 1)/26` and `Q' = (11, 10, 3, 2)/26` have IDENTICAL
   1st, 2nd, and 3rd moments (`26, 234, 2366`), yet strictly different top-1 guessing probability /
   Rényi-∞ min-entropy (`12 ≠ 11`)!
-/

namespace PQCATG.MomentLeakageAmbiguity

open scoped BigOperators

/-- Distinct `B`-signatures occurring in the `A`-fiber `{x | A x = a}`. -/
def fiberImage {X α β : Type*} [Fintype X] [DecidableEq α] [DecidableEq β]
    (A : X → α) (B : X → β) (a : α) : Finset β :=
  (Finset.univ.filter fun x => A x = a).image B

/-- Number of distinct `B`-signatures consistent with summary `A x = a`. -/
def fiberCard {X α β : Type*} [Fintype X] [DecidableEq α] [DecidableEq β]
    (A : X → α) (B : X → β) (a : α) : ℕ :=
  (fiberImage A B a).card

/-- **Theorem 1 (Exact Supplementary Storage Lower Bound — `What-must-survive` Proposition 1):**
If a deterministic encoder saves a label in `Fin L` alongside `A x` and a decoder recovers `B x`
losslessly for every `x`, then EVERY fiber satisfies `fiberCard A B a ≤ L` (hence `⌈log₂ d⌉`
extra bits are strictly necessary). -/
theorem supplementary_storage_pigeonhole_lb {X α β : Type*} [Fintype X]
    [DecidableEq α] [DecidableEq β] (A : X → α) (B : X → β) (L : ℕ)
    (enc : X → Fin L) (dec : α → Fin L → β)
    (hrec : ∀ x : X, dec (A x) (enc x) = B x) (a : α) :
    fiberCard A B a ≤ L := by
  unfold fiberCard fiberImage
  have hsub : (Finset.univ.filter fun x => A x = a).image B ⊆
      (Finset.univ : Finset (Fin L)).image (dec a) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    have hAx : A x = a := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨enc x, Finset.mem_univ _, ?_⟩
    rw [← hAx, hrec x]
  calc ((Finset.univ.filter fun x => A x = a).image B).card
      ≤ ((Finset.univ : Finset (Fin L)).image (dec a)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
    _ = L := by simp

/-- **Theorem 2 (Successive-Task Composition Bound — `What-must-survive` Proposition 2a):**
For any chain of summaries `A`, `B`, `C`, if every `B`-fiber has at most `M` distinct
`C`-signatures, then `fiberCard A C a ≤ fiberCard A B a * M`. -/
theorem fiber_card_composition_le {X α β γ : Type*} [Fintype X]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : X → α) (B : X → β) (C : X → γ) (M : ℕ)
    (hM : ∀ b : β, fiberCard B C b ≤ M) (a : α) :
    fiberCard A C a ≤ fiberCard A B a * M := by
  unfold fiberCard fiberImage
  have hsub : (Finset.univ.filter fun x => A x = a).image C ⊆
      (fiberImage A B a).biUnion (fun b => fiberImage B C b) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨B x, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, rfl⟩
  calc ((Finset.univ.filter fun x => A x = a).image C).card
      ≤ ((fiberImage A B a).biUnion (fun b => fiberImage B C b)).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ fiberImage A B a, (fiberImage B C b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ fiberImage A B a, M := Finset.sum_le_sum fun b _ => hM b
    _ = (fiberImage A B a).card * M := by simp

/-- **Theorem 3 (Independent-Copy Multiplicativity — `What-must-survive` Proposition 2b):**
On Cartesian product inputs `X × Y`, the joint fiber size equals the exact product:
  `fiberCard (A × A') (B × B') (a, a') = fiberCard A B a * fiberCard A' B' a'`. -/
theorem fiber_card_prod_eq {X Y α₁ α₂ β₁ β₂ : Type*} [Fintype X] [Fintype Y]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    (A : X → α₁) (A' : Y → α₂) (B : X → β₁) (B' : Y → β₂) (a : α₁) (a' : α₂) :
    fiberCard (fun p : X × Y => (A p.1, A' p.2)) (fun p : X × Y => (B p.1, B' p.2)) (a, a') =
      fiberCard A B a * fiberCard A' B' a' := by
  unfold fiberCard fiberImage
  have heq : (Finset.univ.filter fun p : X × Y => (A p.1, A' p.2) = (a, a')).image
      (fun p => (B p.1, B' p.2)) =
      ((Finset.univ.filter fun x => A x = a).image B) ×ˢ
      ((Finset.univ.filter fun y => A' y = a').image B') := by
    ext ⟨b₁, b₂⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
  rw [heq, Finset.card_product]

/-- Power-sum moment of order `k` for an integer-scaled discrete distribution `p : Fin n → ℕ`. -/
def momentNat {n : ℕ} (p : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin n, (p i) ^ k

/-- **Theorem 4 (3rd-Order Side-Channel Moment Blindness — Top-2 Guessing Separation):**
The exact 8-outcome distributions from `What-must-survive.pdf` §1 have IDENTICAL 1st, 2nd, and
3rd power-sum moments (`256, 9178, 356800`), yet strictly different top-2 guessing mass
(`94/256 ≠ 93/256`) and 4th moment! -/
theorem moment3_blindness_top2_separation :
    let P : Fin 8 → ℕ := ![48, 46, 37, 36, 28, 27, 18, 16]
    let Q : Fin 8 → ℕ := ![48, 45, 40, 34, 30, 24, 19, 16]
    momentNat P 1 = 256 ∧ momentNat Q 1 = 256 ∧
    momentNat P 2 = 9178 ∧ momentNat Q 2 = 9178 ∧
    momentNat P 3 = 356800 ∧ momentNat Q 3 = 356800 ∧
    P 0 + P 1 = 94 ∧ Q 0 + Q 1 = 93 ∧
    momentNat P 4 ≠ momentNat Q 4 := by
  dsimp only [momentNat]
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- **Theorem 5 (PTE-3 Side-Channel Min-Entropy Blindness — Top-1 Guessing Separation):**
Even on just 4 outcomes, `P' = (12, 8, 5, 1)/26` and `Q' = (11, 10, 3, 2)/26` share IDENTICAL
1st, 2nd, and 3rd statistical moments (`26, 234, 2366`), yet have strictly different top-1
guessing probability / Rényi-∞ min-entropy (`12/26 ≠ 11/26`)! -/
theorem moment3_blindness_min_entropy_separation :
    let P' : Fin 4 → ℕ := ![12, 8, 5, 1]
    let Q' : Fin 4 → ℕ := ![11, 10, 3, 2]
    momentNat P' 1 = 26 ∧ momentNat Q' 1 = 26 ∧
    momentNat P' 2 = 234 ∧ momentNat Q' 2 = 234 ∧
    momentNat P' 3 = 2366 ∧ momentNat Q' 3 = 2366 ∧
    P' 0 = 12 ∧ Q' 0 = 11 ∧
    momentNat P' 4 ≠ momentNat Q' 4 := by
  dsimp only [momentNat]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end PQCATG.MomentLeakageAmbiguity

end