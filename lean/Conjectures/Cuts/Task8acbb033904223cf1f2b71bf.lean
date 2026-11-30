import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

theorem Conjectures.Cuts.Task8acbb033904223cf1f2b71bf :
    ∀ x1 ≤ (20 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (2 : ℕ) < x4 ^ (1 : ℕ) := by
  intro x1 hx1
  refine ⟨24, 577, by omega, by norm_num, by norm_num, by norm_num⟩
