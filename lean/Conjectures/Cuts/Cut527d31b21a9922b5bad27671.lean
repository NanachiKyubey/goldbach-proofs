import Mathlib

-- premise 1 zh：小窗口情形，目标 n 不超过 10^12
-- premise 1 en: the lower band, targets up to 10^12
-- premise 2 zh：大窗口情形，目标 n 超过 10^12
-- premise 2 en: the upper band, targets beyond 10^12
theorem Conjectures.Cuts.Cut527d31b21a9922b5bad27671
    (h1 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (9 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card)
    (h2 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card)
    : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (9 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card := by
  obtain ⟨c1, hc1, h1⟩ := h1
  obtain ⟨c2, hc2, h2⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro x2 hx
  by_cases hband : x2 ≤ (10 : ℕ) ^ (12 : ℕ)
  · have hb := h1 x2 hx hband
    have hle : ⌊min c1 c2 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ ⌊c1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left c1 c2) (sq_nonneg (Real.log ↑x2)))
    omega
  · have hb := h2 x2 (Nat.lt_of_not_le hband)
    have hle : ⌊min c1 c2 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ ⌊c2 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right c1 c2) (sq_nonneg (Real.log ↑x2)))
    omega
