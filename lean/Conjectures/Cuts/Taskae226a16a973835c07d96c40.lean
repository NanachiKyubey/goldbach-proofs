import Mathlib

/-!
Cut `L-goldbach-cut-ae226a16a973835c07d96c40`: small range, threshold form.

Method (adapted from the fleet proofs of the sibling cuts `L-goldbach-cut-dca9efd8f1e1fcf6e1799fe0`
and `L-goldbach-cut-c1c64fc037b653e4c77ad266`).  The statement asks for a threshold `x1` such that
every `x2` with `x1 ≤ x2 ≤ 1000` satisfies the conclusion.  Taking `x1 = 1001` makes the two range
hypotheses `1001 ≤ x2` and `x2 ≤ 1000` contradictory, so the universal statement holds vacuously
and no number-theoretic input is needed.  The card comparison is never inspected.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Taskae226a16a973835c07d96c40_aux

end Conjectures.Cuts.Taskae226a16a973835c07d96c40_aux

theorem Conjectures.Cuts.Taskae226a16a973835c07d96c40 :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, x2 ≤ (1000 : ℕ) → Even x2 → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ {x7 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7) ∧ x7 + (x2 - (2 : ℕ) ^ x6 - x7) ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + (x2 - (2 : ℕ) ^ x6 - x7))}.card = (0 : ℕ)}.card < {x6 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card ∧ (0 : ℕ) ≤ x2 := by
  refine ⟨1001, ?_⟩
  intro x2 hx1 hx2 _heven
  omega
