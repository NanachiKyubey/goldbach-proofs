import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

theorem Conjectures.Goldbach.LinnikSixUnconditional :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1)) := by
  obtain ⟨N₀, hN₀⟩ := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨p, q, a, hp, hq, hEq⟩ := hN₀ N hN hEven
  exact ⟨p, q, hp, hq, a, hEq⟩
