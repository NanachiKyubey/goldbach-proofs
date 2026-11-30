import Mathlib

theorem Conjectures.Cuts.Taskecdc971f4859496ef3539a43 : (∀ (x1 : ℕ), (0 : ℝ) < ↑{x2 ∈ (Finset.range (x1 + (1 : ℕ))).product (Fintype.piFinset fun (x2 : Fin (5 : ℕ)) => Finset.range (x1 + (1 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime (x1 - (x2.1 + ∑ x3 : Fin (5 : ℕ), (2 : ℕ) ^ (x2.2 x3 + (1 : ℕ))))}.card → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ ∃ (x5 : Fin (5 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ))) := by
  intro n h
  classical
  obtain ⟨pa, hpa⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h)
  simp only [Finset.mem_filter] at hpa
  obtain ⟨-, hp, hq⟩ := hpa
  refine ⟨pa.1, n - (pa.1 + ∑ i : Fin 5, 2 ^ (pa.2 i + 1)), hp, hq, pa.2, ?_⟩
  have hq2 : 2 ≤ n - (pa.1 + ∑ i : Fin 5, 2 ^ (pa.2 i + 1)) := hq.two_le
  omega
