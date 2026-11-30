import Mathlib

open Finset

private theorem cyclic_zero_iff {Q a e : ℕ} (ha : a < Q) (he : e < Q) :
    (a + Q - e) % Q = 0 ↔ a = e := by
  by_cases h : a < e
  · rw [Nat.mod_eq_of_lt (by omega : a + Q - e < Q)]
    omega
  · rw [show a + Q - e = (a - e) + Q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : a - e < Q)]
    omega

/-- The zero shift counts the intersection, and summing all shifts counts all pairs. -/
theorem DigitCyclicCorrelation : ∀ (Q : ℕ) (A E : Finset ℕ), 0 < Q →
    A ⊆ Finset.range Q → E ⊆ Finset.range Q →
    let H := fun s : ℕ => ∑ a ∈ A, ∑ e ∈ E, (if (a+Q-e) % Q = s then (1 : ℕ) else 0)
    H 0 = (A ∩ E).card ∧ (∑ s ∈ Finset.range Q, H s) = A.card * E.card := by
  intro Q A E hQ hA hE
  dsimp only
  constructor
  · calc
      _ = ∑ a ∈ A, ∑ e ∈ E, (if a = e then (1 : ℕ) else 0) := by
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro e he
        simp only [cyclic_zero_iff (mem_range.mp (hA ha)) (mem_range.mp (hE he))]
      _ = (A ∩ E).card := by simp
  · rw [sum_comm]
    calc
      _ = ∑ a ∈ A, ∑ e ∈ E, ∑ s ∈ range Q, (if (a+Q-e) % Q = s then (1 : ℕ) else 0) := by
        exact sum_congr rfl fun _ _ => sum_comm
      _ = A.card * E.card := by simp [Nat.mod_lt _ hQ]

theorem Conjectures.Cuts.Task35a6d1e7cbfb944a5fbc3dbc : (∀ (x1 : ℕ) (x2 x3 : Finset ℕ),   (0 : ℕ) < x1 →     x2 ⊆ Finset.range x1 →       x3 ⊆ Finset.range x1 →         have x7 : ℕ → ℕ := fun (x7 : ℕ) => ∑ x8 ∈ x2, ∑ x9 ∈ x3, if (x8 + x1 - x9) % x1 = x7 then (1 : ℕ) else (0 : ℕ);         x7 (0 : ℕ) = (x2 ∩ x3).card ∧ ∑ x8 ∈ Finset.range x1, x7 x8 = x2.card * x3.card) := DigitCyclicCorrelation
