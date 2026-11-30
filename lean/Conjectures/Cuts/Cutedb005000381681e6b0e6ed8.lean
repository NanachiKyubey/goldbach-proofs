import Mathlib

-- child 1 zh: 处理指数不超过二分之一的较困难情形。
-- child 1 en: Treat the harder range where the exponent is at most one half.
-- child 2 zh: 处理指数大于二分之一且不超过一的情形。
-- child 2 en: Treat the range where the exponent is above one half and at most one.

theorem Conjectures.Cuts.Cutedb005000381681e6b0e6ed8
    (h1 : ∀ x1 ≤ (1 / 2 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) →
      ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 →
      ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧
      ∃ (x11 : Fin (6 : ℕ) → ℕ),
        x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧
        (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1)
    (h2 : ∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) →
      ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 →
      ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧
      ∃ (x11 : Fin (6 : ℕ) → ℕ),
        x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧
        (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1) :
    (∀ x1 ≤ (1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) →
      ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 →
      ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧
      ∃ (x11 : Fin (6 : ℕ) → ℕ),
        x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧
        (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1) := by
  intro x1 hxle hxpos hx1
  by_cases hcut : x1 ≤ (1 / 2 : ℝ)
  · exact h1 x1 hcut hxpos hx1
  · exact h2 x1 (lt_of_not_ge hcut) hxpos hx1
