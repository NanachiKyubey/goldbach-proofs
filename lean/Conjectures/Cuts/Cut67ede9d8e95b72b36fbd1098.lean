import Mathlib

-- 拆题：把 Mangoldt 指数和的分母衰减估计按分母大小二分。
-- 前提一：小分母段 q ≤ 向下取整 n^(1/3)，此时 q 较小时可用 Ramanujan 和与平凡估计处理。
-- 前提二：大分母段 q > 向下取整 n^(1/3)（配合 q² ≤ n），典型地需要大筛型的次弧估计。
-- 两段解析工具不同，可独立攻；本文件用分母的二分把两段前提合回原命题。
-- 说明：两个子前提分别只在原命题上多一个分母条件，二分由 le_or_lt 完成。

theorem Conjectures.Cuts.Cut67ede9d8e95b72b36fbd1098
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x9 : ℤ) (x10 : ℝ),               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x9.natAbs.Coprime x6 → x6 ≤ ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊ →                     have x14 : ℝ := |x10 - (↑x9 : ℝ) / (↑x6 : ℝ)|;                     x14 ≤ (1 : ℝ) / ((↑x6 : ℝ) * √(↑x5 : ℝ)) →                       have x16 : ℝ := Max.max (↑x6 : ℝ) ((↑x6 : ℝ) * (↑x5 : ℝ) * x14);                       (2 : ℝ) * ‖x1 x5 x10‖ ≤ (↑x5 : ℝ) ^ x2 * (↑x5 : ℝ) / √x16)
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x9 : ℤ) (x10 : ℝ),               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x9.natAbs.Coprime x6 → ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x6 →                     have x14 : ℝ := |x10 - (↑x9 : ℝ) / (↑x6 : ℝ)|;                     x14 ≤ (1 : ℝ) / ((↑x6 : ℝ) * √(↑x5 : ℝ)) →                       have x16 : ℝ := Max.max (↑x6 : ℝ) ((↑x6 : ℝ) * (↑x5 : ℝ) * x14);                       (2 : ℝ) * ‖x1 x5 x10‖ ≤ (↑x5 : ℝ) ^ x2 * (↑x5 : ℝ) / √x16) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x9 : ℤ) (x10 : ℝ),               (0 : ℕ) < x6 →                 x6 ^ (2 : ℕ) ≤ x5 →                   x9.natAbs.Coprime x6 →                     have x14 : ℝ := |x10 - (↑x9 : ℝ) / (↑x6 : ℝ)|;                     x14 ≤ (1 : ℝ) / ((↑x6 : ℝ) * √(↑x5 : ℝ)) →                       have x16 : ℝ := Max.max (↑x6 : ℝ) ((↑x6 : ℝ) * (↑x5 : ℝ) * x14);                       (2 : ℝ) * ‖x1 x5 x10‖ ≤ (↑x5 : ℝ) ^ x2 * (↑x5 : ℝ) / √x16) := by
  intro x1 x2 hx2
  obtain ⟨N₁, k₁⟩ := h₁ x2 hx2
  obtain ⟨N₂, k₂⟩ := h₂ x2 hx2
  refine ⟨max N₁ N₂, ?_⟩
  intro n q hn h2 a δ hq0 hq2 hcop
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  by_cases h : q ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  · exact k₁ n q a₁ h2 a δ hq0 hq2 hcop h
  · have h' : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < q := Nat.lt_of_not_le h
    exact k₂ n q a₂ h2 a δ hq0 hq2 hcop h'
