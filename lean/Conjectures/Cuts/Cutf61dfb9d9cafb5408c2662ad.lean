import Mathlib

-- child 1 zh: 父题在 x1 落入半区间 (0, 1/2] 时的完整断言。
-- child 1 en: The parent claim restricted to x1 in the half-interval (0, 1/2].
-- child 2 zh: 父题在 x1 落入剩余半区间 (1/2, 1] 时的完整断言。
-- child 2 en: The parent claim restricted to x1 in the remaining half-interval (1/2, 1].

theorem Conjectures.Cuts.Cutf61dfb9d9cafb5408c2662ad
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) / 2 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6)
    (h2 : ∀ (x1 : ℝ), (1 : ℝ) / 2 < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6) :
    (∀ x1 ≤ (1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6) := by
  classical
  intro x1 hx1 hpos hx1le
  by_cases h : x1 ≤ (1 : ℝ) / 2
  · exact h1 x1 hpos h
  · exact h2 x1 (by linarith) hx1le
