import Mathlib

-- child 1 zh: 中间范围内的加权素数和为正。 child 1 en: The weighted prime sum is positive in the bounded middle range.
-- child 2 zh: 尾部范围内的加权素数和为正。 child 2 en: The weighted prime sum is positive on the tail.
theorem Conjectures.Cuts.Cuta13144b9d303bab846df4c52 (h₁ : ∀ (x1 : ℕ), (1000000 : ℕ) < x1 → x1 ≤ (10 : ℕ) ^ (12 : ℕ) → (0 : ℝ) < ∑ x3 ∈ Finset.range ((2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x3, (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3) then Real.log ↑((2 : ℕ) * x1 ^ (6 : ℕ) - x3) else (0 : ℝ)) (h₂ : ∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x1 → (0 : ℝ) < ∑ x3 ∈ Finset.range ((2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x3, (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3) then Real.log ↑((2 : ℕ) * x1 ^ (6 : ℕ) - x3) else (0 : ℝ)) : (∀ (x1 : ℕ), (1000000 : ℕ) < x1 → (0 : ℝ) < ∑ x3 ∈ Finset.range ((2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x3, (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3) then Real.log ↑((2 : ℕ) * x1 ^ (6 : ℕ) - x3) else (0 : ℝ)) := by
  intro x1 hlow
  by_cases hb : x1 ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact h₁ x1 hlow hb
  · exact h₂ x1 (lt_of_not_ge hb)
