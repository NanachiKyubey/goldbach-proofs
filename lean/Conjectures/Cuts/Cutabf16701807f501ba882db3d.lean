import Mathlib

-- child 1 zh: 对数平方窗正密度在起点 10^6 ≤ x2 ≤ 10^9 的低段上成立。
-- child 1 en: Positive log-square-window density holds on the low range 10^6 ≤ x2 ≤ 10^9.
-- child 2 zh: 对数平方窗正密度在起点 x2 ≥ 10^9 的高段上成立。
-- child 2 en: The same positive density holds from x2 ≥ 10^9 on.
theorem Conjectures.Cuts.Cutabf16701807f501ba882db3d
    (h1 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (9 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card)
    (h2 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (9 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card := by
  obtain ⟨c1, hc1, H1⟩ := h1
  obtain ⟨c2, hc2, H2⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro x2 hx
  have hL : (0 : ℝ) ≤ Real.log (↑x2 : ℝ) ^ (2 : ℕ) := sq_nonneg _
  by_cases hcut : x2 ≤ (10 : ℕ) ^ (9 : ℕ)
  · refine le_trans ?_ (H1 x2 hx hcut)
    exact Nat.add_le_add_left (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hL)) 1
  · refine le_trans ?_ (H2 x2 (le_of_lt (lt_of_not_ge hcut)))
    exact Nat.add_le_add_left (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hL)) 1
