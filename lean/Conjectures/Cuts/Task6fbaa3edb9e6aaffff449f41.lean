import Mathlib

/-!
Interior box for a tilted unit square.

If `a ≥ |b|` and `a ^ 2 + b ^ 2 = 1` then `b ^ 2 ≤ a ^ 2`, so `a ^ 2 ≥ 1 / 2`; and
`(|a| + |b|) ^ 2 = a ^ 2 + b ^ 2 + 2 * |a| * |b| ≥ 1`, so `|a| + |b| ≥ 1`.  The four wall
inequalities `|a| + |b| ≤ 2 * x`, `|a| + |b| ≤ 2 * (S - x)` therefore force the centre
coordinates into `[1 / 2, S - 1 / 2]`.
-/

namespace Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41_aux

/-- The cosine component of a normalised frame dominates in absolute value, so its square
is at least `1 / 2`. -/
lemma sq_ge_half {a b : ℝ} (h1 : a ≥ |b|) (h2 : a ^ (2 : ℕ) + b ^ (2 : ℕ) = (1 : ℝ)) :
    (1 / 2 : ℝ) ≤ a ^ (2 : ℕ) := by
  have hb : b ^ (2 : ℕ) = |b| ^ (2 : ℕ) := (sq_abs b).symm
  have hn : 0 ≤ |b| := abs_nonneg b
  nlinarith

/-- A unit frame has `|a| + |b| ≥ 1`. -/
lemma abs_add_ge_one {a b : ℝ} (h2 : a ^ (2 : ℕ) + b ^ (2 : ℕ) = (1 : ℝ)) :
    (1 : ℝ) ≤ |a| + |b| := by
  have ha : a ^ (2 : ℕ) = |a| ^ (2 : ℕ) := (sq_abs a).symm
  have hb : b ^ (2 : ℕ) = |b| ^ (2 : ℕ) := (sq_abs b).symm
  have hp : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  have hs : 0 ≤ |a| + |b| := by positivity
  nlinarith

/-- The two wall inequalities for one coordinate put it in `[1 / 2, S - 1 / 2]`. -/
lemma wall {s x S : ℝ} (hs : (1 : ℝ) ≤ s) (h1 : s ≤ (2 : ℝ) * x) (h2 : s ≤ (2 : ℝ) * (S - x)) :
    (1 / 2 : ℝ) ≤ x ∧ x ≤ S - (1 / 2 : ℝ) := by
  constructor <;> linarith

end Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41_aux

theorem Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41 :
    ∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) → (∀ (x6 : Fin (17 : ℕ)), x3 x6 ^ (2 : ℕ) + x4 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x6| + |x4 x6| ≤ (2 : ℝ) * x1 x6 ∧ |x3 x6| + |x4 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x6) ∧ |x3 x6| + |x4 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x3 x6| + |x4 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6)) → ∀ (x7 : Fin (17 : ℕ)), (1 / 2 : ℝ) ≤ x3 x7 ^ (2 : ℕ) ∧ (1 / 2 : ℝ) ≤ x1 x7 ∧ x1 x7 ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ x2 x7 ∧ x2 x7 ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ) := by
  intro x1 x2 x3 x4 hdom hbox i
  obtain ⟨hnorm, hw1, hw2, hw3, hw4⟩ := hbox i
  have hsq := Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41_aux.sq_ge_half (hdom i) hnorm
  have hsum := Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41_aux.abs_add_ge_one hnorm
  obtain ⟨hx1, hx2⟩ :=
    Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41_aux.wall hsum hw1 hw2
  obtain ⟨hy1, hy2⟩ :=
    Conjectures.Cuts.Task6fbaa3edb9e6aaffff449f41_aux.wall hsum hw3 hw4
  exact ⟨hsq, hx1, hx2, hy1, hy2⟩
