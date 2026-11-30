import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- In the absence of a Goldbach pair, the Mangoldt convolution is bounded by
    twice the nonprime Mangoldt mass times `log n`. -/
private theorem vonMangoldt_binary_le_of_no_prime_pair (n : ℕ)
    (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (∑ k ∈ range (n + 1), Λ k * Λ (n - k)) ≤
      2 * (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) * Real.log (n : ℝ) := by
  let f : ℕ → ℝ := fun k => if ¬ k.Prime then Λ k else 0
  have hlog (k : ℕ) (hk : k ≤ n) : Λ k ≤ Real.log (n : ℝ) := by
    rcases eq_or_ne k 0 with rfl | h
    · simpa using Real.log_natCast_nonneg n
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hk))
  have hpoint (k : ℕ) (hk : k ∈ range (n + 1)) :
      Λ k * Λ (n - k) ≤ f k * Real.log (n : ℝ) + f (n - k) * Real.log (n : ℝ) := by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hp : k.Prime
    · have hq : ¬ (n - k).Prime := fun hq => hno ⟨k, n - k, hp, hq, Nat.add_sub_of_le hkn⟩
      calc
        Λ k * Λ (n - k) ≤ Real.log (n : ℝ) * Λ (n - k) :=
          mul_le_mul_of_nonneg_right (hlog k hkn) ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by simp [f, hp, hq, mul_comm]
    · have hf : 0 ≤ f (n - k) := by
        by_cases hq : (n - k).Prime <;> simp [f, hq]
      calc
        Λ k * Λ (n - k) ≤ Λ k * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left (hlog (n - k) (Nat.sub_le _ _))
            ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ f k * Real.log (n : ℝ) + f (n - k) * Real.log (n : ℝ) := by
          rw [show f k = Λ k by simp [f, hp]]
          exact le_add_of_nonneg_right (mul_nonneg hf (Real.log_natCast_nonneg n))
  have hreflect : (∑ k ∈ range (n + 1), f (n - k)) = ∑ k ∈ range (n + 1), f k := by
    simpa only [Nat.add_sub_cancel] using (sum_range_reflect f (n + 1))
  have hmass : (∑ k ∈ range (n + 1), f k) =
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    symm
    refine sum_subset ?_ ?_
    · intro k hk
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Ioc.mp hk).2)
    · intro k hk hk'
      have hz : k = 0 := by
        by_contra h
        exact hk' (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, Nat.lt_succ_iff.mp (mem_range.mp hk)⟩)
      simp [hz]
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        (f k * Real.log (n : ℝ) + f (n - k) * Real.log (n : ℝ)) := sum_le_sum hpoint
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, hreflect, hmass]; ring

/-- Prime powers contribute at most `C * sqrt n * log n` to the binary
    Mangoldt convolution when `n` has no representation as a sum of two primes. -/
theorem Conjectures.Cuts.Taskd4297b9298b241b118588f79 :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
      (∑ k ∈ range (n + 1), Λ k * Λ (n - k)) ≤
        C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2 * C, fun n _ hno => (vonMangoldt_binary_le_of_no_prime_pair n hno).trans ?_⟩
  rw [mul_assoc 2 C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hC (n : ℝ)) (by norm_num)) (Real.log_natCast_nonneg n)
