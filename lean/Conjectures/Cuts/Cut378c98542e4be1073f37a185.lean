import Mathlib

-- child 1 zh: 验证大于八且不超过一百万的有限参数区间内的加权素数配对和严格为正。
-- child 1 en: Establish positivity of the weighted prime pair sum on the finite parameter interval from nine to one million.
-- child 2 zh: 证明参数大于一百万时的加权素数配对和严格为正。
-- child 2 en: Establish positivity of the weighted prime pair sum for every parameter above one million.
theorem Conjectures.Cuts.Cut378c98542e4be1073f37a185
    (h₁ : ∀ (x2 : ℕ), (8 : ℕ) < x2 → x2 ≤ (1000000 : ℕ) → (0 : ℝ) < ∑ x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x5, (if Nat.Prime x5 then Real.log ↑x5 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5) then Real.log ↑((2 : ℕ) * x2 ^ (6 : ℕ) - x5) else (0 : ℝ))
    (h₂ : ∀ (x2 : ℕ), (1000000 : ℕ) < x2 → (0 : ℝ) < ∑ x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x5, (if Nat.Prime x5 then Real.log ↑x5 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5) then Real.log ↑((2 : ℕ) * x2 ^ (6 : ℕ) - x5) else (0 : ℝ)) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → (0 : ℝ) < ∑ x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) with Nat.Prime x5, (if Nat.Prime x5 then Real.log ↑x5 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5) then Real.log ↑((2 : ℕ) * x2 ^ (6 : ℕ) - x5) else (0 : ℝ)) := by
  refine ⟨9, ?_⟩
  intro n _ hlarge
  by_cases hbounded : n ≤ 1000000
  · exact h₁ n hlarge hbounded
  · exact h₂ n (lt_of_not_ge hbounded)
