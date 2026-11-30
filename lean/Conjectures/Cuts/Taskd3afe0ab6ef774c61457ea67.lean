import Mathlib

theorem Conjectures.Cuts.Taskd3afe0ab6ef774c61457ea67 :
    have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         x4 % (4 : ℕ) = (2 : ℕ) →           x4 ≤ (1000 : ℕ) →             ∀ [x8 : DecidablePred (x1 (2 : ℕ))] [x9 : DecidablePred (x1 (3 : ℕ))],               have x10 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);               ((1 : ℝ) + x2) * ↑x10.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x10).card + ↑(Finset.filter (x1 (3 : ℕ)) x10).card := by
  refine ⟨1, one_pos, 1001, ?_⟩
  intro x4 hx4 _ hle
  omega
