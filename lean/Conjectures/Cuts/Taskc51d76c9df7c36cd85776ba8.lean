import Mathlib
import Conjectures.QuadraticPrimes.MidRepeatBlockCost

theorem Conjectures.Cuts.Taskc51d76c9df7c36cd85776ba8 :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ), ↑((x4 ^ (2 : ℕ) + (1 : ℕ)).factorization x5 - (1 : ℕ)) * Real.log ↑x5 ≤ (1 / 1000 : ℝ) * ↑x2 * Real.log ↑x2) := by
  refine ⟨3000, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by omega
  let w : ℕ → ℕ → ℝ := fun n p => ((((n ^ 2 + 1).factorization p - 1 : ℕ)) : ℝ) * Real.log ((p : ℕ) : ℝ)
  have hsub :
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors with x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23,
          w n p) ≤
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
          w n p) := by
    refine Finset.sum_le_sum (fun n _ => ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    · intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hcost :
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors.filter (fun p => x < p),
          w n p) ≤
      Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) :=
    Conjectures.QuadraticPrimes.MidRepeatBlockCost x hx1
  have hpoly : (2 * x) ^ 2 + 1 ≤ x ^ 3 := by nlinarith
  have hpos : (0 : ℝ) < (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := by positivity
  have hlog1 : Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) ≤ Real.log (((x ^ 3 : ℕ) : ℝ)) :=
    Real.log_le_log hpos (by exact_mod_cast hpoly)
  have hlog2 : Real.log (((x ^ 3 : ℕ) : ℝ)) = 3 * Real.log (x : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hx_real : (3000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlog_nonneg : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hprod : 0 ≤ ((x : ℝ) - 3000) * Real.log (x : ℝ) :=
    mul_nonneg (by linarith) hlog_nonneg
  change (∑ n ∈ Finset.Ioc x (2 * x),
      ∑ p ∈ (n ^ 2 + 1).primeFactors with x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23,
        w n p) ≤ (1 / 1000 : ℝ) * (x : ℝ) * Real.log (x : ℝ)
  nlinarith [hsub, hcost, hlog1, hlog2, hprod]
