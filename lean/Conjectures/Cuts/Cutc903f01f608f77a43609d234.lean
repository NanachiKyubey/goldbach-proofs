import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity

theorem Conjectures.Cuts.Cutc903f01f608f77a43609d234
    (h₁ : ∀ (x2 : ℝ), 2 ≤ x2 → x2 ≤ 1000000 →
      have x4 : ℝ := Real.log x2 ^ (2 : ℕ);
      have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};
      have x6 : ℝ := ↑x5.card ^ (2 : ℕ);
      ↑(x5.addEnergy x5) * x4 ≤ 15000 * (x6 * x4 + x6 ^ (2 : ℕ)))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∀ x2 : ℝ, 1000000 < x2 →
      have x4 : ℝ := Real.log x2 ^ (2 : ℕ);
      have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};
      have x6 : ℝ := ↑x5.card ^ (2 : ℕ);
      ↑(x5.addEnergy x5) * x4 ≤ c * (x6 * x4 + x6 ^ (2 : ℕ))) : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         ↑(x5.addEnergy x5) * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ))) := by
  obtain ⟨c, hc, hlarge⟩ := h₂
  refine ⟨max 15000 c, lt_of_lt_of_le hc (le_max_right _ _), ?_⟩
  intro x hx
  have hnn : (0 : ℝ) ≤ ((({x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}).card : ℝ) ^ (2 : ℕ)) * Real.log x ^ (2 : ℕ) + ((({x5 ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * Real.log x ^ (2 : ℕ)) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5}).card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  by_cases h : x ≤ 1000000
  · exact (h₁ x hx h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · exact (hlarge x (lt_of_not_ge h)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
