import Mathlib
import Conjectures.JoshiAbc.FreyHullTransfer

theorem Conjectures.Cuts.Task880cafce63b45ecf5a6f8d72 : (∀ x1 ≤ (6 : ℕ), Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x5 : ℝ), ∀ (x6 x7 : ℕ), (0 : ℕ) < x6 → (0 : ℕ) < x7 → x6.Coprime x7 → (x6 * x7 * (x6 + x7)).primeFactors.prod id < x6 + x7 → Real.log ((16 : ℝ) * (↑x6 ^ (2 : ℕ) + ↑x6 * ↑x7 + ↑x7 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x6 * x7 * (x6 + x7)).primeFactors.prod id) + x5) := by
  intro x1 hx1 hprime h7
  exact absurd h7 (by omega)
