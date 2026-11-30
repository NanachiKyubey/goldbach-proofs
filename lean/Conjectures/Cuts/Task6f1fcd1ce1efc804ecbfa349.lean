import Mathlib

theorem Conjectures.Cuts.Task6f1fcd1ce1efc804ecbfa349 : (∀ (x1 : Finset ℕ) (x2 : ℕ → ℕ) (x3 : ℕ → ℝ) (x4 : ℝ), (0 : ℝ) < x4 → (∀ x6 ∈ x1, x4 ≤ x3 x6) → ↑{x7 ∈ x1 | x2 x7 = (0 : ℕ)}.card * x4 ^ (2 : ℕ) ≤ ∑ x7 ∈ x1, (↑(x2 x7) - x3 x7) ^ (2 : ℕ)) := by
  intro S f g c hc hg
  calc (({x ∈ S | f x = 0} : Finset ℕ).card : ℝ) * c ^ 2
      = ∑ x ∈ S with f x = 0, c ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S with f x = 0, ((f x : ℝ) - g x) ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_filter] at hx
        have hgx := hg x hx.1
        rw [hx.2]
        push_cast
        nlinarith
    _ ≤ ∑ x ∈ S, ((f x : ℝ) - g x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
