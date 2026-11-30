import Mathlib

-- 备选拆法（非退化）：按 x3 的奇偶切分。两条子命题都保留父题的 存在 x1 > 0 / 存在 x2 / 对所有 x3 >= x2 结构，
-- 结论与父题逐字同形，只给 x3 加一条 Even x3（child 1）或 非 Even x3（child 2）假设。
-- 两条都不是空真：区间 [x2, 无穷) 与偶数集 / 奇数集的交都非空，且父题能推出这两条特例。
-- 合并方向：父题的不等式是 x1 * x3 <= 计数（对计数的下界），x1 越小越容易满足，故取 min；阈值取 max。
-- child 1 zh: x3 为偶数的情形：同样的结论。
-- child 2 zh: x3 为奇数的情形：同样的结论。

theorem Conjectures.Cuts.Cute7c8ce76ab51899945509e03
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ))
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ¬ Even x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 ≤ ∑ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x7 ∈ Finset.range ((2 : ℕ) * x3), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x7 ∧ Nat.Prime x8 ∧ x3 ≤ x7 + (2 : ℕ) ^ x5 ∧ x7 + (2 : ℕ) ^ x5 < (2 : ℕ) * x3 ∧ x7 + (2 : ℕ) ^ x5 = x8 + (2 : ℕ) ^ x6 then ↑(1 : ℕ) else (0 : ℝ)) := by
  classical
  obtain ⟨a, ha, xa, hpa⟩ := h₁
  obtain ⟨b, hb, xb, hpb⟩ := h₂
  refine ⟨min a b, lt_min ha hb, max xa xb, ?_⟩
  intro x3 hx3
  have hxa : xa ≤ x3 := le_trans (le_max_left xa xb) hx3
  have hxb : xb ≤ x3 := le_trans (le_max_right xa xb) hx3
  have hnonneg : (0 : ℝ) ≤ (x3 : ℝ) := Nat.cast_nonneg x3
  have hmul₁ : min a b * (x3 : ℝ) ≤ a * (x3 : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left a b) hnonneg
  have hmul₂ : min a b * (x3 : ℝ) ≤ b * (x3 : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right a b) hnonneg
  by_cases hc : Even x3
  · exact le_trans hmul₁ (hpa x3 hxa hc)
  · exact le_trans hmul₂ (hpb x3 hxb hc)
