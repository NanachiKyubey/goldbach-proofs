import Mathlib

-- child 1 zh: Type I 段：全文 Mangoldt 和上 B 由分母 q 主导（qN 乘 e 的绝对值不超过 q）时的同一逐点界，右端用 √q 表示。
-- child 1 en: Type I range for the full Mangoldt sum: the denominator dominates, so the same pointwise bound is stated with sqrt q on the right.
-- child 2 zh: Type II 段：相位项主导（q 小于 qN 乘 e 的绝对值）时的同一逐点界，右端保留 √(qN|e|)，对应 Vaughan 的双线性型尺度。
-- child 2 en: Type II range for the full Mangoldt sum: the phase term dominates, the bilinear regime of Vaughan, and the right side keeps the square root of qN times abs e.
theorem Conjectures.Cuts.Cut5c3e75bed9dbbc631eddebf9
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) ≤ Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5| ≤ ↑x5 → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(↑x5))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) ≤ Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ↑x5 < ↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5| → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) ≤ Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|)) := by
  intro x1 hx1
  obtain ⟨N₁, hN₁⟩ := h₁ x1 hx1
  obtain ⟨N₂, hN₂⟩ := h₂ x1 hx1
  refine ⟨max N₁ N₂, ?_⟩
  intro x4 x5 hN h2 x8 x9 hq hqN hcop hclose hB
  by_cases hcase : ↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5| ≤ (↑x5 : ℝ)
  · have hmax : Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) = ↑x5 := by
      exact max_eq_left hcase
    rw [hmax]
    exact hN₁ x4 x5 (le_trans (le_max_left N₁ N₂) hN) h2 x8 x9 hq hqN hcop hclose hB hcase
  · have hlt : (↑x5 : ℝ) < ↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5| := lt_of_not_ge hcase
    have hmax : Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) = ↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5| := by
      exact max_eq_right (le_of_lt hlt)
    rw [hmax]
    exact hN₂ x4 x5 (le_trans (le_max_right N₁ N₂) hN) h2 x8 x9 hq hqN hcop hclose hB hlt
