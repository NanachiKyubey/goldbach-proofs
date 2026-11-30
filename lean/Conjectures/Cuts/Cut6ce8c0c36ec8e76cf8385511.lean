import Mathlib

-- child 1 zh: 上半侧 psi x1 - x1 不超过 0.94 sqrt x1，附冗余下界。
-- child 2 zh: 下半侧 x1 - psi x1 不超过 0.94 sqrt x1，附冗余下界。

theorem Conjectures.Cuts.Cut6ce8c0c36ec8e76cf8385511
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) →
      -(Chebyshev.psi x1 - x1) ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1) := by
  intro x1 hlo hhi
  obtain ⟨hA, hB⟩ := h₁ x1 hlo hhi
  obtain ⟨hC, _⟩ := h₂ x1 hlo hhi
  exact ⟨abs_le.mpr ⟨by linarith, hA⟩, hB⟩
