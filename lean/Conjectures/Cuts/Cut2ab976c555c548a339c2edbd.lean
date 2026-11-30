import Mathlib

-- child 1 zh: 左半 [10^9, 3·10^9] 上的双侧 ψ 误差界。
-- child 1 en: Two-sided psi error bound on the left block [10^9, 3*10^9].
-- child 2 zh: 右半 (3·10^9, 10^10] 上的同一双侧界。
-- child 2 en: The same two-sided bound on the right block (3*10^9, 10^10].

theorem Conjectures.Cuts.Cut2ab976c555c548a339c2edbd
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x h9 h10
  by_cases hcut : x ≤ (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h1 x h9 hcut
  · exact h2 x (lt_of_not_ge hcut) h10
