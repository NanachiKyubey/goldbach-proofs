import Mathlib

-- child 1 zh: 余 6 模 24 的细分子层上的同一结论。
-- child 2 zh: 其余（模 24 不为 6）子层上的同一结论。

theorem Conjectures.Cuts.Cut2b6c2c21b96e05c6b78ad6c7
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ¬x2 % (12 : ℕ) = (0 : ℕ) → x2 % (24 : ℕ) = (6 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ¬x2 % (12 : ℕ) = (0 : ℕ) → ¬(x2 % (24 : ℕ) = (6 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ¬x2 % (12 : ℕ) = (0 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨n1, h1'⟩ := h₁
  obtain ⟨n2, h2'⟩ := h₂
  refine ⟨max n1 n2, ?_⟩
  intro x2 hle hEven h6 h12
  by_cases h : x2 % (24 : ℕ) = (6 : ℕ)
  · exact h1' x2 (le_trans (le_max_left _ _) hle) hEven h6 h12 h
  · exact h2' x2 (le_trans (le_max_right _ _) hle) hEven h6 h12 h
