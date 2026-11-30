import Mathlib

-- child 1 zh: 在实数区间 [8×10⁹, 10¹⁰] 上，ψ 的绝对误差至多为 0.94√x。
-- child 1 en: On the real interval [8×10⁹, 10¹⁰], the absolute error of ψ is at most 0.94√x.
-- child 2 zh: 在实数区间 [10¹⁰, 10¹²] 上，ψ 的绝对误差至多为 0.94√x。
-- child 2 en: On the real interval [10¹⁰, 10¹²], the absolute error of ψ is at most 0.94√x.
theorem Conjectures.Cuts.Cutcbf29d2b45a1ae0ee521822e
    (first : ∀ (x1 : ℝ), (8000000000 : ℝ) ≤ x1 →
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
  · exact first n (by exact_mod_cast hnlo) (by exact_mod_cast hn)
  · have hlo : (10 : ℕ) ^ (10 : ℕ) ≤ n := (lt_of_not_ge hn).le
    have hhi : n ≤ (10 : ℕ) ^ (12 : ℕ) := hnhi.trans (by decide)
    exact second n (by exact_mod_cast hlo) (by exact_mod_cast hhi)
