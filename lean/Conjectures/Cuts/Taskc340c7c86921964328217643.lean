import Mathlib

theorem Conjectures.Cuts.Taskc340c7c86921964328217643 :
    (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           x4 ≤ (10 : ℕ) ^ (12 : ℕ) →             have x8 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);             ((1 : ℝ) + x2) * ↑x8.card + (1 : ℝ) ≤ (2 : ℝ) * ↑{x9 : ℕ | x9 ∈ x8 ∧ x1 (2 : ℕ) x9}.ncard) := by
  dsimp only
  refine ⟨1, by norm_num, (10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x4 hx3 _hev hxle
  omega
