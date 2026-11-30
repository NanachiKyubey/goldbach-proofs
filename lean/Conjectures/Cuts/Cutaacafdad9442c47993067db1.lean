import Mathlib

-- child 1 zh: 区间 (5·10^8, 7.5·10^8] 上的同一上界。
-- child 1 en: The same bound on (5e8, 7.5e8].
-- child 2 zh: 区间 (7.5·10^8, 10^9] 上的同一上界。
-- child 2 en: The same bound on (7.5e8, 1e9].

theorem Conjectures.Cuts.Cutaacafdad9442c47993067db1
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 →
      (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < x1 →
      x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (7 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 →
      (75 : ℝ) * (10 : ℝ) ^ (7 : ℕ) < x1 →
      x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) < x1 →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h10 h9 h5
  by_cases hmid : x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (7 : ℕ)
  · exact h₁ x1 h10 h5 hmid
  · exact h₂ x1 h10 (lt_of_not_ge hmid) h9
