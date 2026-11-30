import Mathlib

-- child 1 zh: 在 10^10 ≤ x ≤ 10^19 上证明 Büthe ψ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided Büthe psi error bound on the large finite interval.
-- child 2 zh: 在 10^10 ≤ x ≤ 10^19 上证明 Büthe ψ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided Büthe psi error bound on the large finite interval.

theorem Conjectures.Cuts.Cut454bb8927050f004a2786545
    (hUpper : ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x → x ≤ (10 : ℝ) ^ 19 →
      Chebyshev.psi x - x ≤ 0.94 * Real.sqrt x)
    (hLower : ∀ x : ℝ, (10 : ℝ) ^ 10 ≤ x → x ≤ (10 : ℝ) ^ 19 →
      -(0.94 * Real.sqrt x) ≤ Chebyshev.psi x - x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hxlower hxupper
  exact abs_le.mpr ⟨hLower x hxlower hxupper, hUpper x hxlower hxupper⟩
