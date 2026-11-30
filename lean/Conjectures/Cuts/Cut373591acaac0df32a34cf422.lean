import Mathlib
import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

-- 拆题：把二进窗口 (n/2, n] 在 3n/4 处二分。
-- 前提一：较短的前段 (n/2, 3n/4] 上，主弧系数的实部有正线性下界（常数 c1）。
-- 前提二：较长的后段 (3n/4, n] 上，同一下界成立（常数 c2）。
-- 两段覆盖整个窗口；父命题取 min c1 c2 作为统一下界，逐点按 m 所在段取对应前提。
-- 说明：二进窗口的分段是标准的 dyadic 分解，两段可用不同的主弧估计。

theorem Conjectures.Cuts.Cut373591acaac0df32a34cf422
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, ∀ x10 ∈ Finset.Ioc (x8 / (2 : ℕ)) ((3 * x8) / (4 : ℕ)), Even x10 → x6 * (↑x8 : ℝ) ≤ (fourierCoeffOn zero_lt_one ((x2 x3 x8).indicator fun (x13 : ℝ) => x1 x8 x13 ^ (2 : ℕ)) (↑x10 : ℤ)).re)
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, ∀ x10 ∈ Finset.Ioc ((3 * x8) / (4 : ℕ)) x8, Even x10 → x6 * (↑x8 : ℝ) ≤ (fourierCoeffOn zero_lt_one ((x2 x3 x8).indicator fun (x13 : ℝ) => x1 x8 x13 ^ (2 : ℕ)) (↑x10 : ℤ)).re) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, ∀ x10 ∈ Finset.Ioc (x8 / (2 : ℕ)) x8, Even x10 → x6 * (↑x8 : ℝ) ≤ (fourierCoeffOn zero_lt_one ((x2 x3 x8).indicator fun (x13 : ℝ) => x1 x8 x13 ^ (2 : ℕ)) (↑x10 : ℤ)).re) := by
  intro x1 x2
  intro θ hθ1 hθ2
  obtain ⟨c₁, hc₁, N₁, k₁⟩ := h₁ θ hθ1 hθ2
  obtain ⟨c₂, hc₂, N₂, k₂⟩ := h₂ θ hθ1 hθ2
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, ?_⟩
  intro n hn m hm hem
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hm1 : n / 2 < m := (Finset.mem_Ioc.mp hm).1
  have hm2 : m ≤ n := (Finset.mem_Ioc.mp hm).2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  by_cases h : m ≤ (3 * n) / 4
  · have hmem : m ∈ Finset.Ioc (n / (2 : ℕ)) ((3 * n) / (4 : ℕ)) := Finset.mem_Ioc.mpr ⟨hm1, h⟩
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hn0) (k₁ n a₁ m hmem hem)
  · have hmem : m ∈ Finset.Ioc ((3 * n) / (4 : ℕ)) n := Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_le h, hm2⟩
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hn0) (k₂ n a₂ m hmem hem)
