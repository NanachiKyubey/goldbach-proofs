import Mathlib

theorem Conjectures.Cuts.Task87474945b0f3947acc2f69ba :
    (∀ (x1 x2 : ℕ) (x3 : Finset ℕ), ∑ x4 ∈ Finset.Icc (1 : ℕ) (x2 - x1), (↑{x5 ∈ x3 | x5 + x4 ∈ x3}.card : ℝ) ≤ (↑x3.card : ℝ) ^ (2 : ℕ)) := by
  intro x5 x6 A
  let H := Finset.Icc 1 (x6 - x5)
  have hfiber (p : ℕ) : ({h ∈ H | p + h ∈ A}).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun h => p + h)
    · intro h hh
      exact (Finset.mem_filter.mp hh).2
    · intro h _ k _ heq
      exact Nat.add_left_cancel heq
  have hcount : ∑ h ∈ H, ({p ∈ A | p + h ∈ A}).card ≤ A.card ^ 2 := calc
    ∑ h ∈ H, ({p ∈ A | p + h ∈ A}).card
        = ∑ h ∈ H, ∑ p ∈ A, if p + h ∈ A then 1 else 0 := by
          simp only [Finset.card_filter]
    _ = ∑ p ∈ A, ∑ h ∈ H, if p + h ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ A, ({h ∈ H | p + h ∈ A}).card := by simp only [Finset.card_filter]
    _ ≤ ∑ _p ∈ A, A.card := Finset.sum_le_sum fun p _ => hfiber p
    _ = A.card ^ 2 := by simp [pow_two]
  exact_mod_cast hcount
