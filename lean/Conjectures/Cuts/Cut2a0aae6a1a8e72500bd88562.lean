import Mathlib

theorem Conjectures.Cuts.Cut2a0aae6a1a8e72500bd88562
    (first : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (second : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (50000000000 : ℕ) →
      |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤
        (94 / 100 : ℝ) * √↑x1 := by
  intro n hnlo hnhi
  have hsum : (∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (n : ℝ) := by
    have hrange : Finset.Icc 0 n = Finset.range (n + 1) := by
      ext k
      simp
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hrange]
  rw [hsum, show (94 / 100 : ℝ) = 0.94 by norm_num]
  by_cases hn : n ≤ (10 : ℕ) ^ (10 : ℕ)
  · have hlo : (10 : ℕ) ^ (6 : ℕ) ≤ n := (by decide : (10 : ℕ) ^ (6 : ℕ) ≤ 8000000000).trans hnlo
    exact first n (by exact_mod_cast hlo) (by exact_mod_cast hn)
  · have hlo : (10 : ℕ) ^ (10 : ℕ) ≤ n := (lt_of_not_ge hn).le
    have hhi : n ≤ (10 : ℕ) ^ (12 : ℕ) := hnhi.trans (by decide)
    exact second n (by exact_mod_cast hlo) (by exact_mod_cast hhi)
