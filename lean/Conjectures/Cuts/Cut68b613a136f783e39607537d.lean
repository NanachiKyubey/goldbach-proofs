import Mathlib

-- child 1 zh: 特征权重下素数平方分母的抵消估计（指数参数不超过一时）。
-- child 1 en: The prime-square denominator cancellation estimate, restricted to parameters at most one.
-- child 2 zh: 同一命题在指数参数大于一时的情形。
-- child 2 en: The same statement for parameters above one.

theorem Conjectures.Cuts.Cut68b613a136f783e39607537d
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → (1 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3)) := by
  intro x1 x2 x3 hx3
  by_cases h : x3 ≤ (1 : ℝ)
  · exact h₁ x3 hx3 h
  · exact h₂ x3 hx3 (lt_of_not_ge h)
