import Mathlib

-- child 1 zh: 吸收区：Kumchev 已覆盖的尺度 N^(5/12) < B ≤ N^(9/20) 上的素数项 Mangoldt 指数和界。
-- child 1 en: Absorbed range: the prime-part Mangoldt exponential sum bound for N^(5/12) < B <= N^(9/20), the scale covered by Kumchev.
-- child 2 zh: 开放区：B > N^(9/20) 的尺度（直到 B ≤ √N）上的素数项 Mangoldt 指数和界，这是本题真正未解决的部分。
-- child 2 en: Open range: the same prime-part bound for B > N^(9/20) up to B <= sqrt N, the part that remains unresolved.

theorem Conjectures.Cuts.Cutd09e2877eabd4ed79e15d47d (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (9 / 20 : ℝ) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ↑x4 ^ (9 / 20 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → (2 : ℝ) * ‖∑ x15 ∈ Finset.range x4 with Nat.Prime x15, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro x1 hx1
  obtain ⟨N₁, hN₁⟩ := h₁ x1 hx1
  obtain ⟨N₂, hN₂⟩ := h₂ x1 hx1
  refine ⟨max N₁ N₂, ?_⟩
  intro x4 x5 hN h2 x8 x9 hq hqN ha hA h5
  by_cases h920 : Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (9 / 20 : ℝ)
  · exact hN₁ x4 x5 (le_trans (le_max_left N₁ N₂) hN) h2 x8 x9 hq hqN ha hA h5 h920
  · exact hN₂ x4 x5 (le_trans (le_max_right N₁ N₂) hN) h2 x8 x9 hq hqN ha hA h5 (not_le.mp h920)
