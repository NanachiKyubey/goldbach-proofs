import Mathlib

namespace Conjectures.Cuts.Task6fbe5cd814a7e61910cae804_aux

lemma pointwise (x3 : ℕ → ℝ) (x4 : ℝ) (n : ℕ) (hx4 : (0 : ℝ) < x4)
    (_h0 : (0 : ℝ) ≤ x3 n) (h1 : x3 n < x4 / (2 : ℝ)) :
    (x4 / (2 : ℝ)) ^ (2 : ℕ) ≤ (x3 n - x4) ^ (2 : ℕ) := by
  have hle : x4 / (2 : ℝ) ≤ x4 - x3 n := by linarith
  have ha : (0 : ℝ) ≤ x4 - x3 n := by linarith
  have hb : (0 : ℝ) ≤ x4 / (2 : ℝ) := by linarith
  have hmul : (0 : ℝ) ≤ (x4 - x3 n - x4 / (2 : ℝ)) * (x4 - x3 n + x4 / (2 : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end Conjectures.Cuts.Task6fbe5cd814a7e61910cae804_aux

theorem Conjectures.Cuts.Task6fbe5cd814a7e61910cae804 :
    ∀ (x1 x2 : Finset ℕ) (x3 : ℕ → ℝ) (x4 : ℝ), (0 : ℝ) < x4 → (∀ x6 ∈ x2, x6 ∈ x1 ∧ x3 x6 < x4 / (2 : ℝ)) → (∀ x7 ∈ x1, (0 : ℝ) ≤ x3 x7) → ↑x2.card * (x4 / (2 : ℝ)) ^ (2 : ℕ) ≤ ∑ x8 ∈ x1, (x3 x8 - x4) ^ (2 : ℕ) := by
  intro x1 x2 x3 x4 hx4 hsub hnonneg
  have hsub' : x2 ⊆ x1 := fun a ha => (hsub a ha).1
  have hpoint : ∀ x8 ∈ x2, (x4 / (2 : ℝ)) ^ (2 : ℕ) ≤ (x3 x8 - x4) ^ (2 : ℕ) := by
    intro x8 hx8
    exact Conjectures.Cuts.Task6fbe5cd814a7e61910cae804_aux.pointwise x3 x4 x8 hx4
      (hnonneg x8 (hsub' hx8)) (hsub x8 hx8).2
  calc (↑x2.card : ℝ) * (x4 / (2 : ℝ)) ^ (2 : ℕ)
      = ∑ x8 ∈ x2, (x4 / (2 : ℝ)) ^ (2 : ℕ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x8 ∈ x2, (x3 x8 - x4) ^ (2 : ℕ) := Finset.sum_le_sum hpoint
    _ ≤ ∑ x8 ∈ x1, (x3 x8 - x4) ^ (2 : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun i _ _ => sq_nonneg _)
