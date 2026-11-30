import Mathlib

-- child 1 en: one-sided model comparison for tolerances in (0, 1/2]
-- child 1 zh: 容差在 (0, 1/2] 上的单侧模型比较
-- child 2 en: one-sided model comparison for tolerances in (1/2, 1]
-- child 2 zh: 容差在 (1/2, 1] 上的单侧模型比较

theorem Conjectures.Cuts.Cut801c8003906e22646f992a18
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 2 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5)
    (h₂ : ∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5) := by
  classical
  intro x1 hpos hle
  by_cases h : x1 ≤ (1 / 2 : ℝ)
  · exact h₁ x1 hpos h
  · exact h₂ x1 (not_le.mp h) hle
