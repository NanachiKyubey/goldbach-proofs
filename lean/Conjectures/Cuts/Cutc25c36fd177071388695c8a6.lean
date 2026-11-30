import Mathlib

-- child 1 zh: 父题在 x1 落入 (0, 1/3] 时的完整断言。
-- child 1 en: The parent claim restricted to x1 in (0, 1/3].
-- child 2 zh: 父题在 x1 落入 (1/3, 2/3] 时的完整断言。
-- child 2 en: The parent claim restricted to x1 in (1/3, 2/3].
-- child 3 zh: 父题在 x1 落入 (2/3, 1] 时的完整断言。
-- child 3 en: The parent claim restricted to x1 in (2/3, 1].

theorem Conjectures.Cuts.Cutc25c36fd177071388695c8a6
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) / 3 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6)
    (h2 : ∀ (x1 : ℝ), (1 : ℝ) / 3 < x1 → x1 ≤ (2 : ℝ) / 3 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6)
    (h3 : ∀ (x1 : ℝ), (2 : ℝ) / 3 < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6) :
    (∀ x1 ≤ (1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6) := by
  classical
  intro x1 hx1 hpos hx1le
  by_cases hA : x1 ≤ (1 : ℝ) / 3
  · exact h1 x1 hpos hA
  · have hA2 : (1 : ℝ) / 3 < x1 := by linarith
    by_cases hB : x1 ≤ (2 : ℝ) / 3
    · exact h2 x1 hA2 hB
    · have hB2 : (2 : ℝ) / 3 < x1 := by linarith
      exact h3 x1 hB2 hx1le
