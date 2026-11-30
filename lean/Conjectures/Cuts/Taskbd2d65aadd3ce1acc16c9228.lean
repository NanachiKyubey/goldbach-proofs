import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Density relaxation: if the counting bound at `3/2 + e` holds and `d ≤ e`, then the
bound at `3/2 + d` holds.

Method: `x1 ≤ x2` gives `3/2 + x1 ≤ 3/2 + x2`; since the multiplicity `x3 : ℕ` is
nonnegative as a real number, multiplying by it preserves the inequality
(`mul_le_mul_of_nonneg_right`), and adding the common term `x4` preserves it again.
The bound is then transitive.  No estimate is used: the statement is pure
order arithmetic.
-/

namespace Conjectures.Cuts.Taskbd2d65aadd3ce1acc16c9228_aux

lemma density_relax {x1 x2 : ℝ} {x3 : ℕ} {x4 x5 : ℝ} (h : x1 ≤ x2)
    (hb : ((3 / 2 : ℝ) + x2) * (x3 : ℝ) + x4 ≤ x5) :
    ((3 / 2 : ℝ) + x1) * (x3 : ℝ) + x4 ≤ x5 := by
  have hshift : (3 / 2 : ℝ) + x1 ≤ (3 / 2 : ℝ) + x2 := by linarith
  have hmul : ((3 / 2 : ℝ) + x1) * (x3 : ℝ) ≤ ((3 / 2 : ℝ) + x2) * (x3 : ℝ) :=
    mul_le_mul_of_nonneg_right hshift (Nat.cast_nonneg x3)
  linarith

end Conjectures.Cuts.Taskbd2d65aadd3ce1acc16c9228_aux

theorem Conjectures.Cuts.Taskbd2d65aadd3ce1acc16c9228 :
  ∀ (x1 x2 : ℝ) (x3 : ℕ) (x4 x5 : ℝ), x1 ≤ x2 → ((3 / 2 : ℝ) + x2) * ↑x3 + x4 ≤ x5 → ((3 / 2 : ℝ) + x1) * ↑x3 + x4 ≤ x5 := by
  intro x1 x2 x3 x4 x5 h hb
  exact Conjectures.Cuts.Taskbd2d65aadd3ce1acc16c9228_aux.density_relax h hb
