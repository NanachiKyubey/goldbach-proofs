import Mathlib

-- child 1 en: Almost-monochromatic rectangle bound when the row count is at most the square of the rank.
-- child 1 zh: 当行数不超过秩的平方时布尔矩阵近似单色矩形的面积下界。
-- child 2 en: Almost-monochromatic rectangle bound when the row count exceeds the square of the rank.
-- child 2 zh: 当行数严格大于秩的平方时布尔矩阵近似单色矩形的面积下界。
theorem Conjectures.Cuts.Cutc5950520ccc4bb434369db79
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → x2 ≤ x4.rank ^ (2 : ℕ) →
      ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ),
        (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧
        (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < x2 →
      ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ),
        (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧
        (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x9 : Finset (Fin x2)) (x10 : Finset (Fin x3)) (x11 : ℝ), (x11 = (0 : ℝ) ∨ x11 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x12 ∈ x9.product x10 | x4 x12.1 x12.2 ≠ x11}.card ≤ x9.card * x10.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₁ with ⟨c₁, hc₁, hh₁⟩
  rcases h₂ with ⟨c₂, hc₂, hh₂⟩
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), ?_⟩
  intro m n M hm hn hbool hrank
  have hr_nonneg : (0 : ℝ) ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_or_gt m (M.rank ^ 2) with hle | hgt
  · rcases hh₁ m n M hm hn hbool hrank hle with ⟨R, C, v, hv, herr, harea⟩
    refine ⟨R, C, v, hv, herr, harea.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hr_nonneg)
  · rcases hh₂ m n M hm hn hbool hrank hgt with ⟨R, C, v, hv, herr, harea⟩
    refine ⟨R, C, v, hv, herr, harea.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hr_nonneg)
