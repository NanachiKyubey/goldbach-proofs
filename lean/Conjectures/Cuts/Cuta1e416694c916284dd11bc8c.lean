import Mathlib

-- child 1 zh: 把参数 x2 为偶数的分支抽成独立前提：在该分支上已有统一正常数与目标单色矩形下界。
-- child 1 en: Extract the even branch of the parameter x2 as an independent premise: a uniform positive constant and the target monochromatic rectangle bound are assumed on that branch.
-- child 2 zh: 把参数 x2 为奇数的分支抽成独立前提：在该分支上已有另一个统一正常数与目标单色矩形下界。
-- child 2 en: Extract the odd branch of the parameter x2 as an independent premise: another uniform positive constant and the target monochromatic rectangle bound are assumed on that branch.

theorem Conjectures.Cuts.Cuta1e416694c916284dd11bc8c
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → Even x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → (↑x2 : ℝ).rpow (49999 / 100000 : ℝ) < (↑x10.rank : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → ¬ Even x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → (↑x2 : ℝ).rpow (49999 / 100000 : ℝ) < (↑x10.rank : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ)))
    : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 x4 : ℕ), (1000 : ℕ) ≤ x2 → (0 : ℕ) < x3 → (0 : ℕ) < x4 → x3 ≤ (2 : ℕ) ^ x2 → x4 ≤ (2 : ℕ) ^ x2 → ∀ (x10 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x11 : Fin x3) (x12 : Fin x4), x10 x11 x12 = (0 : ℝ) ∨ x10 x11 x12 = (1 : ℝ)) → x10.rank ≤ x2 → (↑x2 : ℝ).rpow (49999 / 100000 : ℝ) < (↑x10.rank : ℝ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x10 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₁ with ⟨a, ha_pos, ha⟩
  rcases h₂ with ⟨b, hb_pos, hb⟩
  refine ⟨max a b, lt_of_lt_of_le ha_pos (le_max_left a b), ?_⟩
  intro R m n hR hm hn hm2 hn2 M hbool hrank hhigh
  by_cases heven : Even R
  · rcases ha R m n hR heven hm hn hm2 hn2 M hbool hrank hhigh with ⟨A, B, v, hmono, harea⟩
    refine ⟨A, B, v, hmono, ?_⟩
    refine le_trans harea ?_
    apply mul_le_mul_of_nonneg_left
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_right (le_max_left a b) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ)) (49999 / 100000 : ℝ))
    · positivity
  · rcases hb R m n hR heven hm hn hm2 hn2 M hbool hrank hhigh with ⟨A, B, v, hmono, harea⟩
    refine ⟨A, B, v, hmono, ?_⟩
    refine le_trans harea ?_
    apply mul_le_mul_of_nonneg_left
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_right (le_max_right a b) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ)) (49999 / 100000 : ℝ))
    · positivity
