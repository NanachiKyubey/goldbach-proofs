import Mathlib

theorem not_task :
    ¬ (∀ (x1 : ℕ), Nat.Prime x1 → ∀ (x3 : Finset (ℕ × ℕ)),
      (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) → (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ) →
      (2 : ℝ) * (↑x1 : ℝ) + (↑{x6 ∈ (x3 ×ˢ x3) ×ˢ x3 |
        (x6.1.1.1 < x6.1.2.1 ∨ x6.1.1.1 = x6.1.2.1 ∧ x6.1.1.2 < x6.1.2.2) ∧
        (x6.1.2.1 < x6.2.1 ∨ x6.1.2.1 = x6.2.1 ∧ x6.1.2.2 < x6.2.2) ∧
        ((↑x6.1.2.1 : ℤ) - (↑x6.1.1.1 : ℤ)) * ((↑x6.2.2 : ℤ) - (↑x6.1.1.2 : ℤ)) =
        ((↑x6.1.2.2 : ℤ) - (↑x6.1.1.2 : ℤ)) * ((↑x6.2.1 : ℤ) - (↑x6.1.1.1 : ℤ))}.card : ℝ) ≤
        (↑x3.card : ℝ)) := by
  intro h
  let S : Finset (ℕ × ℕ) := (Finset.range 3).product (Finset.range 2)
  have hS : ∀ x4 ∈ S, x4.1 < 3 ∧ x4.2 < 3 := by decide
  have hcard : S.card = 6 := by decide
  have hpre : (2 : ℝ) * (↑(3 : ℕ) : ℝ) ≤ (↑S.card : ℝ) := by
    rw [hcard]; norm_num
  have hconcl := h 3 (by decide) S hS hpre
  have hT : {x6 ∈ (S ×ˢ S) ×ˢ S |
      (x6.1.1.1 < x6.1.2.1 ∨ x6.1.1.1 = x6.1.2.1 ∧ x6.1.1.2 < x6.1.2.2) ∧
      (x6.1.2.1 < x6.2.1 ∨ x6.1.2.1 = x6.2.1 ∧ x6.1.2.2 < x6.2.2) ∧
      ((↑x6.1.2.1 : ℤ) - (↑x6.1.1.1 : ℤ)) * ((↑x6.2.2 : ℤ) - (↑x6.1.1.2 : ℤ)) =
      ((↑x6.1.2.2 : ℤ) - (↑x6.1.1.2 : ℤ)) * ((↑x6.2.1 : ℤ) - (↑x6.1.1.1 : ℤ))}.card = 2 := by
    decide
  rw [hT, hcard] at hconcl
  norm_num at hconcl

theorem Conjectures.Cuts.Refutea375b2d091075f5c3429a582 : ¬ (∀ (x1 : ℕ), Nat.Prime x1 → ∀ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) → (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ) → (2 : ℝ) * (↑x1 : ℝ) + (↑{x6 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x6.1.1.1 < x6.1.2.1 ∨ x6.1.1.1 = x6.1.2.1 ∧ x6.1.1.2 < x6.1.2.2) ∧ (x6.1.2.1 < x6.2.1 ∨ x6.1.2.1 = x6.2.1 ∧ x6.1.2.2 < x6.2.2) ∧ ((↑x6.1.2.1 : ℤ) - (↑x6.1.1.1 : ℤ)) * ((↑x6.2.2 : ℤ) - (↑x6.1.1.2 : ℤ)) = ((↑x6.1.2.2 : ℤ) - (↑x6.1.1.2 : ℤ)) * ((↑x6.2.1 : ℤ) - (↑x6.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)) := by
  first
  | exact not_task
