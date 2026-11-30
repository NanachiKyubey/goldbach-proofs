import Mathlib

theorem Conjectures.Cuts.Taskb3dca2c009f931ad807ece9a :
    ∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → Real.log ↑(x1 ^ (2 : ℕ) + (1 : ℕ)) = ∑ x3 ∈ (x1 ^ (2 : ℕ) + (1 : ℕ)).primeFactors, ↑((x1 ^ (2 : ℕ) + (1 : ℕ)).factorization x3) * Real.log ↑x3 := by
  intro x1 _
  have h := (Real.log_nat_eq_sum_factorization (x1 ^ (2 : ℕ) + (1 : ℕ))).symm
  simp only [Finsupp.sum, Nat.support_factorization] at h
  push_cast at h ⊢
  exact h.symm
