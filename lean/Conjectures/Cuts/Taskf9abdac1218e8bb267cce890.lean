import Mathlib

open Finset

private theorem color_count (a b c : Fin 3) :
    (∑ d : Fin 3, if a ≠ d ∧ b ≠ d ∧ c ≠ d then 1 else 0) +
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
        (1 : ℕ) + (if a = b ∧ b = c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem Conjectures.Cuts.Taskf9abdac1218e8bb267cce890 : (have x1 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x1 : Finset (ℕ × ℕ)) => {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 ≠ x2.1.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}; ∀ (x2 : Finset (ℕ × ℕ)) (x3 : ℕ × ℕ → Fin (3 : ℕ)),   have x4 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := x1 x2;   have x5 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := {x5 ∈ x4 | x3 x5.1.1 = x3 x5.1.2 ∧ x3 x5.1.2 = x3 x5.2};   have x6 : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := {x6 ∈ x4 | x3 x6.1.1 ≠ x3 x6.1.2 ∧ x3 x6.1.1 ≠ x3 x6.2 ∧ x3 x6.1.2 ≠ x3 x6.2};   ∑ x7 : Fin (3 : ℕ), (x1 ({x8 ∈ x2 | x3 x8 ≠ x7})).card + x6.card = x4.card + x5.card) := by
  intro triples points color
  dsimp only
  have delete (d : Fin 3) :
      triples (points.filter (fun p => color p ≠ d)) =
        (triples points).filter (fun t =>
          color t.1.1 ≠ d ∧ color t.1.2 ≠ d ∧ color t.2 ≠ d) := by
    ext t
    simp only [triples, mem_filter, mem_product]
    tauto
  simp_rw [delete, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ =>
    color_count (color t.1.1) (color t.1.2) (color t.2))
