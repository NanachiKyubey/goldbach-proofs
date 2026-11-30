import Mathlib

-- child 1 zh: 行模式数不超过 2 的 300 次方乘以秩的 49999/100000 次方时的情形：同一行重复出现，配合该行的多数位给出单色矩形
-- child 1 en: the case where the number of distinct row patterns is at most 2 to the power 300 times the rank to the power 49999 over 100000: a repeated row together with its majority bit gives the rectangle
-- child 2 zh: 行模式数超过该阈值时的剩余情形
-- child 2 en: the residual case where the number of distinct row patterns exceeds that threshold

theorem Conjectures.Cuts.Cute68da4dd6ff2591ceac75bda
    (h₁ : ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < (Set.range x4).ncard → x4.rank ^ (2 : ℕ) < (Set.range x4.transpose).ncard → (Set.range x4).ncard ≤ Real.rpow (2 : ℝ) (300 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (301 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < (Set.range x4).ncard → x4.rank ^ (2 : ℕ) < (Set.range x4.transpose).ncard → Real.rpow (2 : ℝ) (300 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) < (Set.range x4).ncard → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (301 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < (Set.range x4).ncard → x4.rank ^ (2 : ℕ) < (Set.range x4.transpose).ncard → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  refine ⟨301, by norm_num, ?_⟩
  intro x2 x3 x4 h2 h3 hbool hrank hrow hcol
  by_cases hcase : (Set.range x4).ncard ≤ Real.rpow (2 : ℝ) (300 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))
  · exact h₁ x2 x3 x4 h2 h3 hbool hrank hrow hcol hcase
  · exact h₂ x2 x3 x4 h2 h3 hbool hrank hrow hcol (lt_of_not_ge hcase)
