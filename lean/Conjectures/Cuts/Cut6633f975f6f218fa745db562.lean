import Mathlib

-- child 1 zh: 偶数窗口端点时，吸收范围 Mangoldt 指数和满足目标界。
-- child 1 en: For even window endpoints the Mangoldt exponential sum meets the target bound on the absorbed range.
-- child 2 zh: 奇数窗口端点时同一界成立。
-- child 2 en: For odd window endpoints the same bound holds.

theorem Conjectures.Cuts.Cut6633f975f6f218fa745db562
    (h0 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → (Even x4) → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|)))
    (h2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → (Odd x4) → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (5 / 12 : ℝ) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro x1 hx1
  obtain ⟨X0, h0'⟩ := h0 x1 hx1
  obtain ⟨X2, h2'⟩ := h2 x1 hx1
  refine ⟨max X0 X2, ?_⟩
  intro x4 x5 hx h2le
  have hX0 : X0 ≤ x4 := le_trans (le_max_left _ _) hx
  have hX2 : X2 ≤ x4 := le_trans (le_max_right _ _) hx
  rcases Nat.even_or_odd x4 with hev | hodd
  · exact h0' x4 x5 hX0 h2le hev
  · exact h2' x4 x5 hX2 h2le hodd
