import Mathlib

-- 拆法（角度 3：归一化归约）：在宽行情形（秩平方小于行数）下按行数相对
-- 2 的秩次方做二分为两个独立闭合前提。2 的秩次方是互异行模式数的上界，
-- 因此行数不超过 2 的秩次方时行数落在秩平方与 2 的秩次方之间的中等区；
-- 行数超过 2 的秩次方时鸽巢原理强制大量重复行类型（重度重复区）。
-- 两区互补且不交，父题每个实例都落在其中一个区，前提 h1 或 h2 分别给出该区的结论。
-- child 1 zh: 中等重复分支：行数在秩平方与 2 的秩次方之间时的近似单色矩形面积下界。
-- child 1 en: Moderate-duplication branch: near-monochromatic rectangle area bound when the row count lies between rank squared and 2 to the rank.
-- child 2 zh: 重度重复分支：行数超过 2 的秩次方时的近似单色矩形面积下界。
-- child 2 en: Heavy-duplication branch: near-monochromatic rectangle area bound when the row count exceeds 2 to the rank.

theorem Conjectures.Cuts.Cut9daee02218a9d6de78fde6fe
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < x2 → x2 ≤ (2 : ℕ) ^ x4.rank →
      ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ),
        (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧
        (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ),
      (0 : ℕ) < x2 → (0 : ℕ) < x3 →
      (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) →
      (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < x2 → (2 : ℕ) ^ x4.rank < x2 →
      ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ),
        (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧
        (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧
        (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < x2 → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  rcases h₁ with ⟨c₁, hc₁, hh₁⟩
  rcases h₂ with ⟨c₂, hc₂, hh₂⟩
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), ?_⟩
  intro m n M hm hn hbool hrank hwide
  have hr_nonneg : (0 : ℝ) ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_or_gt m (2 ^ M.rank) with hle | hgt
  · rcases hh₁ m n M hm hn hbool hrank hwide hle with ⟨R, C, v, hv, herr, harea⟩
    refine ⟨R, C, v, hv, herr, harea.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hr_nonneg)
  · rcases hh₂ m n M hm hn hbool hrank hwide hgt with ⟨R, C, v, hv, herr, harea⟩
    refine ⟨R, C, v, hv, herr, harea.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hr_nonneg)
