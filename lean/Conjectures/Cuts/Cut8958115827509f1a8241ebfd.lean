import Mathlib

-- child 1 zh: 偶界情形。对每个偶数界 B，存在 x 大于 B，使 c 乘 x 不超过区间 (x, 2x] 上的二次 Mangoldt 质量。
-- child 1 en: Even-bound case. For every even bound B there is x above B with c times x at most the quadratic Mangoldt mass on the block (x, 2x].
-- child 2 zh: 奇界情形。对每个奇数界 B，存在 x 大于 B，使 c 乘 x 不超过同一区间上的二次 Mangoldt 质量。
-- child 2 en: Odd-bound case. For every odd bound B there is x above B with c times x at most the same quadratic Mangoldt mass.
-- 组合理由：两个前提按界 B 的奇偶划分，互斥且覆盖全部自然数；取两者常数中的较小者即可，因为 x 非负。
-- Composition: the two premises split the bound by parity, are exclusive and cover every natural number; the smaller constant works since x is nonnegative.

theorem Conjectures.Cuts.Cut8958115827509f1a8241ebfd
    (h₁ : let block := fun x : ℕ => Finset.Ioc x (2*x); let lam := fun x : ℕ => ∑ n ∈ block x, ArithmeticFunction.vonMangoldt (n^2+1); ∃ c : ℝ, 0<c ∧ ∀ B : ℕ, Even B → ∃ x : ℕ, B<x ∧ c*x ≤ lam x)
    (h₂ : let block := fun x : ℕ => Finset.Ioc x (2*x); let lam := fun x : ℕ => ∑ n ∈ block x, ArithmeticFunction.vonMangoldt (n^2+1); ∃ c : ℝ, 0<c ∧ ∀ B : ℕ, Odd B → ∃ x : ℕ, B<x ∧ c*x ≤ lam x) :
    (let block := fun x : ℕ => Finset.Ioc x (2*x); let lam := fun x : ℕ => ∑ n ∈ block x, ArithmeticFunction.vonMangoldt (n^2+1); ∃ c : ℝ, 0<c ∧ ∀ B : ℕ, ∃ x : ℕ, B<x ∧ c*x ≤ lam x) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨c1, hc1, h1⟩ := h₁
  obtain ⟨c2, hc2, h2⟩ := h₂
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro B
  rcases Nat.even_or_odd B with hB | hB
  · obtain ⟨x, hxB, hx⟩ := h1 B hB
    refine ⟨x, hxB, ?_⟩
    calc min c1 c2 * (x : ℝ) ≤ c1 * (x : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg x)
      _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := hx
  · obtain ⟨x, hxB, hx⟩ := h2 B hB
    refine ⟨x, hxB, ?_⟩
    calc min c1 c2 * (x : ℝ) ≤ c2 * (x : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg x)
      _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := hx
