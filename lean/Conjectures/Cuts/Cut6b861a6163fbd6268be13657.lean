import Mathlib

-- Range-halving cut at 10^25: the frozen statement of L-goldbach-cut-4f8c7de36f7ef5230565d6f8 is split into two
-- independent closed sub-claims on the two remaining pieces of the range, and the
-- parent follows by a single case split at the cut point.
-- Source: frozen statement of L-goldbach-cut-4f8c7de36f7ef5230565d6f8 (Mertens upper bound, tail x > 10^19).
-- child 1 en: lower piece of the range, same conclusion as the parent.
-- child 2 en: upper piece of the range, same conclusion as the parent.

theorem Conjectures.Cuts.Cut6b861a6163fbd6268be13657
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (25 : ℕ) → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (25 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only at h₁ h₂ ⊢
  intro x hx₁
  by_cases h : x ≤ (10 : ℝ) ^ (25 : ℕ)
  · exact h₁ x hx₁ h
  · exact h₂ x (le_of_lt (not_le.mp h))
