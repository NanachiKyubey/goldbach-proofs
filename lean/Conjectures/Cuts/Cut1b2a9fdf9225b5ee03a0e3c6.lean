import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 二倍区间内的孪生素数对计数最终至少为 X 除以 log X 的平方。
-- child 1 en: The dyadic twin-pair count is eventually at least X divided by log X squared.
-- child 2 zh: 任意常数倍的 √(2X)·log(2+2X) 最终都被 X/(log X)^2 吸收。
-- child 2 en: Any fixed multiple of sqrt(2X)*log(2+2X) is eventually absorbed by X/(log X)^2.

theorem Conjectures.Cuts.Cut1b2a9fdf9225b5ee03a0e3c6
    (h₁ : ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X →
      ↑X / (Real.log ↑X) ^ (2 : ℕ) ≤
        ↑{x6 ∈ Finset.Ioc X ((2 : ℕ) * X) | Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))}.card)
    (h₂ : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * (√((2 : ℝ) * ↑X) * Real.log ((2 : ℝ) + (2 : ℝ) * ↑X)) ≤
        ↑X / (Real.log ↑X) ^ (2 : ℕ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
      x1 * (√((2 : ℝ) * ↑x4) * Real.log ((2 : ℝ) + (2 : ℝ) * ↑x4)) ≤
        ↑{x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) | Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))}.card) := by
  obtain ⟨N₀, hS⟩ := h₁
  intro c hc
  obtain ⟨N, hN⟩ := h₂ c hc
  refine ⟨max N N₀, ?_⟩
  intro X hX
  have hNX : N ≤ X := by omega
  have hN₀X : N₀ ≤ X := by omega
  exact le_trans (hN X hNX) (hS X hN₀X)
