import Mathlib

namespace Conjectures.Cuts.Task24006b21be8e2d5c1a1cffab_aux

lemma budget_nonneg (x : ℕ) : (0 : ℝ) ≤ (3 / 50 : ℝ) * ((x : ℝ) * Real.log (x : ℝ)) := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h
    simp [Real.log_zero]
  · have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    have hl : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg h1
    positivity

end Conjectures.Cuts.Task24006b21be8e2d5c1a1cffab_aux

theorem Conjectures.Cuts.Task24006b21be8e2d5c1a1cffab :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Ioc x1 ((2 : ℕ) * x1); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ↑x2 * Real.log ↑x2; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.range x4 | x4 ∣ x5 ^ (2 : ℕ) + x3}; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Ioc x4 (((2 : ℕ) * x4) ^ (2 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x4) ^ (132301 : ℕ)}; have x5 : ℕ → ℕ → Finset ℕ := fun (x5 x6 : ℕ) => {x7 ∈ x1 x5 | x6 ^ (100000 : ℕ) ≤ x7 ^ (132301 : ℕ)}; have x6 : ℕ → ℕ → ℝ → ℝ := fun (x6 x7 : ℕ) (x8 : ℝ) => (2 : ℝ) * Real.pi * ↑x7 * x8 / ↑x6; have x7 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x7 x8 x9 x10 : ℕ) => (∑ x11 ∈ x3 x7 x9, ∑ x12 ∈ x5 x8 x9, Real.cos (x6 x9 x10 (↑x12 - ↑x11))) / ↑x9; have x8 : ℕ → Bool → Finset ℕ := fun (x8 : ℕ) (x9 : Bool) => {x10 ∈ Finset.Ico (1 : ℕ) x8 | if x9 = Bool.true then Min.min x10 (x8 - x10) ≤ x8.sqrt else x8.sqrt < Min.min x10 (x8 - x10)}; have x9 : ℕ → ℕ → ℕ → Bool → ℝ := fun (x9 x10 x11 : ℕ) (x12 : Bool) => (∑ x13 ∈ x8 x11 x12, x7 x9 x10 x11 x13) * Real.log ↑x11; ∃ (x10 : ℕ), ∀ x11 ≥ x10, (∑ x13 ∈ x4 x11, if x13 ^ (5 : ℕ) ≤ x11 ^ (6 : ℕ) ∧ x13 ≤ x11 then x9 (1 : ℕ) x11 x13 Bool.true else (0 : ℝ)) ≤ (3 / 50 : ℝ) * x2 x11 := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine ⟨0, fun x11 _ => ?_⟩
  have hsum : (∑ x13 ∈ x4 x11, if x13 ^ (5 : ℕ) ≤ x11 ^ (6 : ℕ) ∧ x13 ≤ x11 then
      x9 (1 : ℕ) x11 x13 Bool.true else (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    have hp' : p ∈ Finset.Ioc x11 (((2 : ℕ) * x11) ^ (2 : ℕ) + (1 : ℕ)) :=
      (Finset.mem_filter.mp hp).1
    have hgt : x11 < p := (Finset.mem_Ioc.mp hp').1
    have hnot : ¬ (p ^ (5 : ℕ) ≤ x11 ^ (6 : ℕ) ∧ p ≤ x11) :=
      fun h => absurd h.2 (Nat.not_le.mpr hgt)
    simp [hnot]
  rw [hsum]
  exact Conjectures.Cuts.Task24006b21be8e2d5c1a1cffab_aux.budget_nonneg x11
