import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

theorem Conjectures.Cuts.Task04af190025ef49e8eed1805a :
    (∀ (x1 : ℝ), (1 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x4 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) ∧ (↑(∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1) := by
  have root : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) := by
    obtain ⟨N, hN⟩ := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
    refine ⟨N, fun n hn he => ?_⟩
    obtain ⟨p, q, a, hp, hq, ha⟩ := hN n hn he
    exact ⟨p, q, hp, hq, a, ha⟩
  intro c hc
  obtain ⟨N, hN⟩ := root
  refine ⟨N, fun n hn => ?_⟩
  intros
  obtain ⟨p, q, hp, hq, a, ha⟩ := hN n hn (by assumption)
  refine ⟨p, q, hp, hq, a, ⟨ha, ?_⟩⟩
  have hn1 : 1 ≤ n := by
    have hp2 := Nat.Prime.two_le hp
    have hq2 := Nat.Prime.two_le hq
    omega
  have hS : (∑ i : Fin (6 : ℕ), (2 : ℕ) ^ (a i + (1 : ℕ))) ≤ n := by omega
  calc (↑(∑ i : Fin (6 : ℕ), (2 : ℕ) ^ (a i + (1 : ℕ))) : ℝ)
      ≤ (n : ℝ) := by exact_mod_cast hS
    _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
