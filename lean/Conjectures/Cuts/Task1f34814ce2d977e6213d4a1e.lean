import Mathlib

/-!
Cut `L-goldbach-cut-1f34814ce2d977e6213d4a1e`: the constant demanded by the parent statement is
positive, so the explicit constant `1 / 2` can be used.

Method: the statement is the closed numerical inequality `(0 : ℝ) < (1 / 2 : ℝ)` with no
quantifiers, no casts and no division subtleties (`1 / 2` is real division, hence `0.5`).  It is
closed by `norm_num`, which reduces both sides to rationals and decides the comparison.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task1f34814ce2d977e6213d4a1e : (0 : ℝ) < (1 / 2 : ℝ) := by
  norm_num
