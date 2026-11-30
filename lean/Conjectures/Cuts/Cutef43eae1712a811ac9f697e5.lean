import Mathlib

-- Cut for L-no-three-in-line-cut-300ecafc038c80c114649c79 (module Conjectures.Cuts.Cutef43eae1712a811ac9f697e5).
-- child 1 zh: 构造段。对每个素数边长 x1，盒子里存在一个点集 x3，其基数至少 2*x1；
--            这一段只谈「造得出来、够大」，不谈共线三元组的记账。
-- child 1 en: The construction half. For every prime side length x1 there is a point set x3 in the
--            box whose cardinality is at least 2*x1. This branch only asserts that a large enough
--            set exists, and says nothing about counting collinear triples.
-- child 2 zh: 记账段。任何落在盒子里且基数至少 2*x1 的点集，其共线三元组数都能被
--            |x3| - 2*x1 吸收，从而满足原不等式。
-- child 2 en: The accounting half. For any point set inside the box with cardinality at least
--            2*x1, the number of collinear triples is absorbed by |x3| - 2*x1, yielding the frozen
--            inequality.
-- The parent runs both halves on the same witness.

theorem Conjectures.Cuts.Cutef43eae1712a811ac9f697e5
    (h₁ : ∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ))
    (h₂ : ∀ (x1 : ℕ), Nat.Prime x1 → ∀ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) → (2 : ℝ) * (↑x1 : ℝ) ≤ (↑x3.card : ℝ) → (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)) :
    ∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ) := by
  intro x1 hp
  obtain ⟨s, hs_box, hs_card⟩ := h₁ x1 hp
  exact ⟨s, hs_box, h₂ x1 hp s hs_box hs_card⟩
