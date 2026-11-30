import Mathlib

-- child 1 zh: 偶数参数情形的同一网格构造。
-- child 1 en: The same grid construction for even parameters.
-- child 2 zh: 奇数参数情形的同一网格构造。
-- child 2 en: The same grid construction for odd parameters.

theorem Conjectures.Cuts.Cuta4ba02df5d920bef39204fc2
    (h₁ : ∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → Even x1 →
      have x3 : ℕ := x1 * x1
      ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧
        (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 →
          ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠
            ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧
        (24 : ℕ) * x3 + (15 : ℕ) * x1 < (16 : ℕ) * x4.card)
    (h₂ : ∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → Odd x1 →
      have x3 : ℕ := x1 * x1
      ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧
        (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 →
          ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠
            ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧
        (24 : ℕ) * x3 + (15 : ℕ) * x1 < (16 : ℕ) * x4.card) :
    (∀ (x1 : ℕ),   (4 : ℕ) ≤ x1 →     have x3 : ℕ := x1 * x1;     ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (24 : ℕ) * x3 + (15 : ℕ) * x1 < (16 : ℕ) * x4.card) := by
  intro x1 hx1
  rcases Nat.even_or_odd x1 with heven | hodd
  · exact h₁ x1 hx1 heven
  · exact h₂ x1 hx1 hodd
