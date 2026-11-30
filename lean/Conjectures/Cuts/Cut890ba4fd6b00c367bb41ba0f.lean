import Mathlib

-- child 1 zh: 偶起点：对 x2 ≥ 10⁶ 的偶数起点，对数平方窗中的良好整数至少为 1 + ⌊x1·log²x2⌋。
-- child 1 en: Even starts: for even x2 at least 10^6, the log-square window carries at least 1 + floor(x1 log^2 x2) good integers.
-- child 2 zh: 奇起点：对 x2 ≥ 10⁶ 的奇数起点，同一窗口同样承载至少 1 + ⌊x1·log²x2⌋ 个良好整数。
-- child 2 en: Odd starts: for odd x2 at least 10^6, the same window again carries at least 1 + floor(x1 log^2 x2) good integers.

theorem Conjectures.Cuts.Cut890ba4fd6b00c367bb41ba0f
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → Even x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → ¬ Even x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) := by
  obtain ⟨c₁, hc₁, hb₁⟩ := h₁
  obtain ⟨c₂, hc₂, hb₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro x2 hx2
  have hlog : (0 : ℝ) ≤ Real.log (x2 : ℝ) ^ (2 : ℕ) := sq_nonneg _
  by_cases h : Even x2
  · have hmul : min c₁ c₂ * Real.log (x2 : ℝ) ^ (2 : ℕ) ≤ c₁ * Real.log (x2 : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hlog
    exact le_trans (Nat.add_le_add_left (Nat.floor_mono hmul) 1) (hb₁ x2 hx2 h)
  · have hmul : min c₁ c₂ * Real.log (x2 : ℝ) ^ (2 : ℕ) ≤ c₂ * Real.log (x2 : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hlog
    exact le_trans (Nat.add_le_add_left (Nat.floor_mono hmul) 1) (hb₂ x2 hx2 h)
