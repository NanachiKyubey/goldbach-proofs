import Mathlib

theorem Conjectures.Cuts.Taskc8c2d40fefeb525bcc8d4e79 :
∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → x2 ≤ (100000000 : ℕ) → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x8 ∧ |(↑x8 : ℤ) + (↑x9 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ) := by
  refine ⟨100000001, fun x2 h1 h2 h3 _ _ => ?_⟩
  omega
