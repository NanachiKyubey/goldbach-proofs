import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 解析核心拆为终段一致下界：存在正实数 c 与阈值 N，使每个 X ≥ N 的严格短窗内，孪生素数对计数至少为 c 乘 X 除以 log X 的平方。
-- child 1 en: Analytic core as an eventual uniform bound: some positive real c and a threshold N such that every X at least N has at least c times X over squared log X twin pairs in the strict short window.
-- child 2 zh: 序结构边界前提：任意两个自然数截点都能被同一个 X 同时超过，用于把终段阈值与任意下界合并。
-- child 2 en: Order-theoretic boundary premise: any two natural cutoffs can be exceeded by one common X, used to merge the tail threshold with an arbitrary lower bound.

theorem Conjectures.Cuts.Cut6972af5c3a31c70b6219976b
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ X : ℕ, N ≤ X →
      c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.range ((2 : ℕ) * X + (1 : ℕ)) |
          X < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * X ∧
            Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
    (h₂ : ∀ B : ℕ, ∀ N : ℕ, ∃ X : ℕ, B < X ∧ N ≤ X) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ (∀ (x2 : ℕ), (0 : ℤ) ≤ ↑x2) ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨c, hc, N, _, htail⟩ := h₁
  refine ⟨c, hc, ?_, ?_⟩
  · intro x2
    exact_mod_cast (Nat.zero_le x2)
  · intro B
    obtain ⟨X, hBX, hNX⟩ := h₂ B N
    exact ⟨X, hBX, htail X hNX⟩
