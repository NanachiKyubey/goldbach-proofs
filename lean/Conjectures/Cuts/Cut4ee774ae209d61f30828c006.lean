import Mathlib

-- premise 1 zh：低段情形，目标 n 不超过 10^8
-- premise 1 en: the lower band, targets up to 10^8
-- premise 2 zh：高段情形，目标 n 超过 10^8
-- premise 2 en: the upper band, targets beyond 10^8
theorem Conjectures.Cuts.Cut4ee774ae209d61f30828c006
    (h1 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (8 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x5 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧ Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card}.card)
    (h2 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (9 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x5 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧ Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card}.card)
    : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (9 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x5 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧ Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card}.card := by
  obtain ⟨c1, hc1, h1⟩ := h1
  obtain ⟨c2, hc2, h2⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro x2 hlo hhi
  by_cases hband : x2 ≤ (10 : ℕ) ^ (8 : ℕ)
  · have hb := h1 x2 hlo hband
    have hle : ⌊min c1 c2 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ ⌊c1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left c1 c2) (sq_nonneg (Real.log ↑x2)))
    omega
  · have hb := h2 x2 (Nat.lt_of_not_le hband) hhi
    have hle : ⌊min c1 c2 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ ⌊c2 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right c1 c2) (sq_nonneg (Real.log ↑x2)))
    omega
