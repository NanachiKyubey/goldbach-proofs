import Mathlib

-- child 1 zh: 精确有理频率情形（x 恰为 a/q）：保留全部原有假设，在 x9 = x8/x5 时证明同一逐点界。
-- child 1 en: Exact rational-frequency case (x = a/q): keep all original hypotheses and prove the same pointwise bound when x9 = x8/x5.
-- child 2 zh: 扰动频率情形（x 偏离 a/q）：保留全部原有假设，在 x9 不等于 x8/x5 时证明同一逐点界。
-- child 2 en: Perturbed-frequency case (x away from a/q): keep all original hypotheses and prove the same pointwise bound when x9 differs from x8/x5.

theorem Conjectures.Cuts.Cut0706c184d992c61e0f44801b (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (9 / 20 : ℝ) → x9 = (↑x8 : ℝ) / (↑x5 : ℝ) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (9 / 20 : ℝ) → x9 ≠ (↑x8 : ℝ) / (↑x5 : ℝ) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (9 / 20 : ℝ) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro x1 hx1
  obtain ⟨N₁, hN₁⟩ := h₁ x1 hx1
  obtain ⟨N₂, hN₂⟩ := h₂ x1 hx1
  refine ⟨Max.max N₁ N₂, ?_⟩
  intro x4 x5 hN h2 x8 x9 hq hqN hcop hcl hA hB
  by_cases he : x9 = (↑x8 : ℝ) / (↑x5 : ℝ)
  · exact hN₁ x4 x5 (le_trans (le_max_left _ _) hN) h2 x8 x9 hq hqN hcop hcl hA hB he
  · exact hN₂ x4 x5 (le_trans (le_max_right _ _) hN) h2 x8 x9 hq hqN hcop hcl hA hB he
