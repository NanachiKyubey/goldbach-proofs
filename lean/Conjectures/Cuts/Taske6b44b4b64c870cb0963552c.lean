import Mathlib

open scoped BigOperators

/-!
# L-goldbach-cut-e6b44b4b64c870cb0963552c

Premise 2/2 of the cut of `L-goldbach-cut-4c0b2a791d8064029ecc35c2`: a sum of nonnegative
weights over a finset is monotone in the finset.  This is `Finset.sum_le_sum_of_subset_of_nonneg`
from Mathlib, applied to the hypothesis that the weight is nonnegative everywhere.
-/

theorem Conjectures.Cuts.Taske6b44b4b64c870cb0963552c :
    ∀ (x1 : ℕ × ℕ → ℝ), (∀ (x2 : ℕ × ℕ), (0 : ℝ) ≤ x1 x2) → ∀ (x3 x4 : Finset (ℕ × ℕ)), x3 ⊆ x4 → ∑ x6 ∈ x3, x1 x6 ≤ ∑ x6 ∈ x4, x1 x6 := by
  intro x1 hx1 x3 x4 hsub
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hx1 i)
