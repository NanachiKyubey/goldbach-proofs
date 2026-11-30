import Mathlib

-- child 1 zh: 上侧半支：在 (10^14, 10^15] 上，psi(x) 减 x 不超过 0.94 倍 sqrt x。
-- child 1 en: Upper half: on (10^14, 10^15], psi(x) minus x is at most 0.94 times sqrt x.
-- child 2 zh: 下侧半支：在 (10^14, 10^15] 上，psi(x) 减 x 不小于负的 0.94 倍 sqrt x。
-- child 2 en: Lower half: on (10^14, 10^15], psi(x) minus x is at least minus 0.94 times sqrt x.
-- Two independent directions of one two-sided estimate; their conjunction is the parent.

theorem Conjectures.Cuts.Cutdb17ec2347f7cdc26caf7412
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2
  exact abs_le.mpr ⟨h₂ x1 hx1 hx2, h₁ x1 hx1 hx2⟩
