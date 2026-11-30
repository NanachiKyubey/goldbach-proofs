import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Cuts.Taskf060202300e8b31195bbd735 : (∀ (x1 : ℝ), (1 : ℝ) ≤ x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3) := by
  intro x _
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter Nat.Prime (Finset.range_mono (Nat.ceil_le_floor_add_one x))) ?_
  intro p _ _
  exact one_div_nonneg.mpr (Nat.cast_nonneg p)
