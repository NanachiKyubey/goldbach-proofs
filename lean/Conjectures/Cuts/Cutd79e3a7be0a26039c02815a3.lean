import Mathlib

-- child 1 zh: 下半区间 [5*10^14, 7.5*10^14] 上的单侧 psi 误差界。
-- child 1 en: The one-sided psi error bound on the lower half [5*10^14, 7.5*10^14].
-- child 2 zh: 上半区间 (7.5*10^14, 10^15] 上的同一单侧 psi 误差界。
-- child 2 en: The same one-sided psi error bound on the upper half (7.5*10^14, 10^15].

theorem Conjectures.Cuts.Cutd79e3a7be0a26039c02815a3
    (h₁ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (75 : ℝ) * (10 : ℝ) ^ (13 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hlow hhigh
  by_cases hcut : x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (13 : ℕ)
  · exact h₁ x1 hlow hcut
  · exact h₂ x1 (lt_of_not_ge hcut) hhigh
