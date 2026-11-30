import Mathlib.Tactic

theorem Conjectures.Cuts.Taske911ead9377b9791d6d10610 : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → x2 % (6 : ℕ) = (2 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ) := by
  refine ⟨(1000000 : ℕ) + 1, ?_⟩
  intro x2 h1 h2
  omega
