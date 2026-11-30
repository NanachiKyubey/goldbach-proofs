import Mathlib

theorem Conjectures.Cuts.Task8954ee0edb75e68d9d17afc3 : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (20 : ℕ) → x1 * ↑x3 ≤ ∑ x6 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∑ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), ∑ x8 ∈ Finset.range ((2 : ℕ) * x3), ∑ x9 ∈ Finset.range ((2 : ℕ) * x3), if Nat.Prime x8 ∧ Nat.Prime x9 ∧ x3 ≤ x8 + (2 : ℕ) ^ x6 ∧ x8 + (2 : ℕ) ^ x6 < (2 : ℕ) * x3 ∧ x8 + (2 : ℕ) ^ x6 = x9 + (2 : ℕ) ^ x7 then ↑(1 : ℕ) else (0 : ℝ)) := by
  refine ⟨1, by norm_num, 21, ?_⟩
  intro n hlo hhi
  omega
