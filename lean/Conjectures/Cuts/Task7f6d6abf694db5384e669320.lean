import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-! The threshold `1` is a positive natural number. -/

theorem Conjectures.Cuts.Task7f6d6abf694db5384e669320 : (∃ (x1 : ℕ), (0 : ℕ) < x1) := by
  exact ⟨1, Nat.one_pos⟩
