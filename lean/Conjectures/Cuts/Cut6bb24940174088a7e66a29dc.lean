import Mathlib

-- child 1 zh: 在 10^10 ≤ x ≤ 10^12 上证明同一双侧 ψ 误差界。
-- child 1 en: Prove the same two-sided psi error bound on [10^10, 10^12].
-- child 2 zh: 在 10^12 ≤ x ≤ 10^14 上证明同一双侧 ψ 误差界。
-- child 2 en: Prove the same two-sided psi error bound on [10^12, 10^14].
-- child 3 zh: 在 10^14 ≤ x ≤ 10^15 上证明同一双侧 ψ 误差界。
-- child 3 en: Prove the same two-sided psi error bound on [10^14, 10^15].

theorem Conjectures.Cuts.Cut6bb24940174088a7e66a29dc
    (h₁ : ∀ (x : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (12 : ℕ) →
      |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * √x)
    (h₂ : ∀ (x : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * √x)
    (h₃ : ∀ (x : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (15 : ℕ) →
      |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * √x) :
    (∀ (x : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (15 : ℕ) →
      |Chebyshev.psi x - x| ≤ 0.94 * √x ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x) := by
  intro x hxlo hxhi
  have hbound : |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * √x := by
    by_cases hcut₁ : x ≤ (10 : ℝ) ^ (12 : ℕ)
    · exact h₁ x hxlo hcut₁
    · by_cases hcut₂ : x ≤ (10 : ℝ) ^ (14 : ℕ)
      · exact h₂ x (le_of_not_ge hcut₁) hcut₂
      · exact h₃ x (le_of_not_ge hcut₂) hxhi
  exact ⟨hbound, hxlo⟩
