import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 严格短窗内的孪生对计数满足无界乘开下界：存在正实数 c，使对每个截点 B 都存在 X 大于 B，且 c 倍 X 不超过该窗内孪生对数目乘以 log X 的平方。
-- child 1 en: Multiplied-out unbounded lower bound for the strict-window twin count: there is a positive real c such that for every bound B some X above B satisfies c times X at most the number of twin pairs in the window multiplied by the square of log X.
-- child 2 zh: 尺度合法性：X 至少为 2 时 log X 的平方严格为正；并且所有自然数作为整数非负。
-- child 2 en: Scale admissibility: for X at least 2 the square of log X is strictly positive, and every natural number is nonnegative as an integer.

theorem Conjectures.Cuts.Cuta391f9b3cab8db144e98a21a
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧
      c * (X : ℝ) ≤
        (↑{x4 ∈ Finset.range ((2 : ℕ) * X + (1 : ℕ)) |
          X < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * X ∧
            Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card : ℝ) *
          Real.log (X : ℝ) ^ (2 : ℕ))
    (h₂ : (∀ X : ℕ, 2 ≤ X → 0 < Real.log (X : ℝ) ^ (2 : ℕ)) ∧
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ (∀ (x2 : ℕ), (0 : ℤ) ≤ ↑x2) ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨c, hcpos, hc⟩ := h₁
  refine ⟨c, hcpos, h₂.2, ?_⟩
  intro B
  obtain ⟨X, hBX, hX⟩ := hc (max B 1)
  have hBX' : B < X := lt_of_le_of_lt (le_max_left B 1) hBX
  have hXtwo : 2 ≤ X := by omega
  have hlog2pos : 0 < Real.log (X : ℝ) ^ (2 : ℕ) := h₂.1 X hXtwo
  refine ⟨X, hBX', ?_⟩
  exact (div_le_iff₀ hlog2pos).2 hX
