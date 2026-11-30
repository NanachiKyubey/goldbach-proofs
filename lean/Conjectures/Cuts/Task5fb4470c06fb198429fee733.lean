import Mathlib

theorem Conjectures.Cuts.Task5fb4470c06fb198429fee733 :
    ∀ (x1 : ℕ), (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2, ↑(ArithmeticFunction.moebius x2) * (ArithmeticFunction.vonMangoldt x2 * Real.log ↑x2 + ∑ x3 ∈ x2.divisors, ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x2 / x3)) * if Nat.Prime (x2 + (2 : ℕ)) then Real.log (↑x2 + (2 : ℝ)) else (0 : ℝ)) ≤ (0 : ℝ) := by
  intro x1
  classical
  apply Finset.sum_nonpos
  intro x2 hx2
  rw [Finset.mem_filter] at hx2
  obtain ⟨_, hp⟩ := hx2
  have hμ : (↑(ArithmeticFunction.moebius x2) : ℝ) = -1 := by
    exact_mod_cast ArithmeticFunction.moebius_apply_prime hp
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt x2 * Real.log ↑x2 := by
    refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg ?_)
    exact_mod_cast hp.one_lt.le
  have hsum : 0 ≤ ∑ x3 ∈ x2.divisors,
      ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x2 / x3) :=
    Finset.sum_nonneg fun x3 _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hA : 0 ≤ ArithmeticFunction.vonMangoldt x2 * Real.log ↑x2 +
      ∑ x3 ∈ x2.divisors,
        ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x2 / x3) := by
    linarith
  have hL : 0 ≤ if Nat.Prime (x2 + (2 : ℕ)) then Real.log (↑x2 + (2 : ℝ)) else (0 : ℝ) := by
    split_ifs with h
    · refine Real.log_nonneg ?_
      have h2 : 1 ≤ x2 + 2 := by omega
      exact_mod_cast h2
    · exact le_rfl
  rw [hμ]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hL
