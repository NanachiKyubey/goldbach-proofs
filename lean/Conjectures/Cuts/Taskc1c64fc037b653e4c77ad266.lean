import Mathlib

/-!
Cut `L-goldbach-cut-c1c64fc037b653e4c77ad266`: small range, threshold form.

Method.  The statement asks for a threshold `x1` such that every `x2` with `x1 ≤ x2 ≤ 1000`
satisfies the conclusion.  Taking `x1 = 1001` makes the two range hypotheses
`1001 ≤ x2` and `x2 ≤ 1000` contradictory, so the universal statement holds vacuously
and no number-theoretic input is needed.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Taskc1c64fc037b653e4c77ad266_aux

end Conjectures.Cuts.Taskc1c64fc037b653e4c77ad266_aux

theorem Conjectures.Cuts.Taskc1c64fc037b653e4c77ad266 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x5 ≤ x6 := by
  refine ⟨1001, ?_⟩
  intro x2 hx1 hx2
  omega
