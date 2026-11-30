import Mathlib

-- child 1 zh: 在 10^6 ≤ x ≤ 10^10 上证明 Chebyshev ψ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided Chebyshev psi error bound on the sieve range.
-- child 2 zh: 在 10^6 ≤ x ≤ 10^10 上证明 Chebyshev ψ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided Chebyshev psi error bound on the sieve range.

theorem Conjectures.Cuts.Cut4bfe5d8f32e722bf7d084d85
    (hUpper : ∀ x : ℝ, (10 : ℝ) ^ 6 ≤ x → x ≤ (10 : ℝ) ^ 10 →
      Chebyshev.psi x - x ≤ 0.94 * Real.sqrt x)
    (hLower : ∀ x : ℝ, (10 : ℝ) ^ 6 ≤ x → x ≤ (10 : ℝ) ^ 10 →
      -(0.94 * Real.sqrt x) ≤ Chebyshev.psi x - x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hxlower hxupper
  exact abs_le.mpr ⟨hLower x hxlower hxupper, hUpper x hxlower hxupper⟩
