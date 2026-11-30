import Mathlib

-- Cut for L-log-rank-cut-1dd662531ccf61a5eec1c235 (module Conjectures.Cuts.Cut5700a5e92c901f0f94b9e5a4).
-- child 1 zh: 行数不超过 1000 的情形。这条题问的是「行模式数超过阈值之后」的剩余情形，
--            小行数这一段单独作为一个前提。
-- child 1 en: The case of at most 1000 rows. The task concerns the regime where the number of row
--            patterns exceeds the threshold; the small-row regime is split off as its own premise.
-- child 2 zh: 行数大于 1000 的情形，即原题真正关心的区段。
-- child 2 en: The case of more than 1000 rows, which is the regime the task actually targets.
-- The parent splits on the row count.

theorem Conjectures.Cuts.Cut5700a5e92c901f0f94b9e5a4
    (h₁ : ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → x1 ≤ (1000 : ℕ) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x3 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → (1000 : ℕ) < x1 → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x3 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    ∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x1 → (0 : ℕ) < x2 → (∀ (x6 : Fin x1) (x7 : Fin x2), x3 x6 x7 = (0 : ℝ) ∨ x3 x6 x7 = (1 : ℝ)) → (1 : ℕ) ≤ x3.rank → x3.rank ^ (2 : ℕ) < (Set.range x3).ncard → x3.rank ^ (2 : ℕ) < (Set.range x3.transpose).ncard → Real.rpow (2 : ℝ) ((300 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (↑(Set.range x3).ncard : ℝ) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x3.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x3 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x1 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) ((301 : ℝ) * (↑x3.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  by_cases h : x1 ≤ (1000 : ℕ)
  · exact h₁ x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h
  · exact h₂ x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 (not_le.mp h)
