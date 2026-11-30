import Mathlib

theorem Conjectures.Cuts.Refute9082aa0cc250e87e108f9fb5 : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ), x3 ≤ x4 → Even x4 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x4 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) ∧ (↑(∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1) := by
  intro h
  obtain ⟨p, q, hp, hq, a, heq, _⟩ := h 1 zero_lt_one 4 4 le_rfl (by decide)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hsum : 0 < ∑ i : Fin 6, (2 : ℕ) ^ (a i + 1) :=
    Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty
  omega
