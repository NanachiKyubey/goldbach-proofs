import Mathlib

theorem Conjectures.Cuts.Task1a8a37259c8776bc46a90367 : (∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 ≤ (30 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ), x1 < x4 ∧ x4 < x5 ∧ x5 ≤ x4 + (4 : ℕ) ∧ Nat.Prime x4 ∧ Nat.Prime x5) := by
  intro n h1 h2
  by_cases h : n ≤ 28
  · exact ⟨29, 31, by omega, by norm_num, by omega, by norm_num, by norm_num⟩
  · have hn : n = 29 ∨ n = 30 := by omega
    rcases hn with rfl | rfl <;>
      exact ⟨37, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
