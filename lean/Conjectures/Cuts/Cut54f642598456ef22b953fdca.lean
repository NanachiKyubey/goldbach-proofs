import Mathlib
import Conjectures.QuadraticPrimes.MidSingleRepeatSplit

-- child 1 en: Bound the repeated prime-factor multiplicity excess in the middle prime band by one thousandth of x log x.
-- child 1 zh: 将中段素因子区间内重复素因子重数超出部分的加权对数和上界控制在千分之一倍 x log x 以内。
-- child 2 en: Bound the simple prime-factor incidence logarithmic sum in the middle prime band by 459 thousandths of x log x.
-- child 2 zh: 将中段素因子区间内单次素因子关联对数和上界控制在千分之四百五十九倍 x log x 以内。

theorem Conjectures.Cuts.Cut54f642598456ef22b953fdca
    (h_rep : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 →
      ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2),
        ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ),
          (((x4 ^ (2 : ℕ) + (1 : ℕ)).factorization x5 - (1 : ℕ) : ℕ) : ℝ) * Real.log ↑x5 ≤ (1 / 1000 : ℝ) * ↑x2 * Real.log ↑x2)
    (h_simp : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 →
      ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2),
        ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ),
          Real.log ↑x5 ≤ (459 / 1000 : ℝ) * ↑x2 * Real.log ↑x2) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 →
      ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2),
        ∑ x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ),
          ↑((x4 ^ (2 : ℕ) + (1 : ℕ)).factorization x5) * Real.log ↑x5 ≤ (46 / 100 : ℝ) * ↑x2 * Real.log ↑x2) := by
  obtain ⟨N1, h1⟩ := h_rep
  obtain ⟨N2, h2⟩ := h_simp
  refine ⟨max N1 N2, fun x hx => ?_⟩
  have hb1 := h1 x ((le_max_left N1 N2).trans hx)
  have hb2 := h2 x ((le_max_right N1 N2).trans hx)
  have hsplit :
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors with x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23,
          (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) =
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors with x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23,
          Real.log (p : ℝ)) +
      (∑ n ∈ Finset.Ioc x (2 * x),
        ∑ p ∈ (n ^ 2 + 1).primeFactors with x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧ p ^ 20 ≤ n ^ 23,
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    exact Conjectures.QuadraticPrimes.MidSingleRepeatSplit n _ (Finset.filter_subset _ _)
  linarith
