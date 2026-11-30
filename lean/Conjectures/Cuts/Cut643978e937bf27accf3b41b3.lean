import Mathlib

/-!
# Cut of `L-goldbach-cut-30d6167cb5bef8095cb37ba3`

The frozen child is a conjunction: the Chebyshev psi upper bound on `[10^10, 10^19]`
together with the nonnegativity condition `0 ≤ x1`.  We split the conjunction into its
two components and reassemble them.
-/

-- child 1 zh: 在 [10^10, 10^19] 上证明 Chebyshev ψ 的上界 ψ(x1) − x1 ≤ 0.94√x1。
-- child 1 en: Prove the Chebyshev psi upper bound psi(x1) - x1 <= 0.94 sqrt(x1) on [10^10, 10^19].
-- child 2 zh: 由 x1 为非负实数直接得到的非负性条件。
-- child 2 en: The nonnegativity condition 0 <= x1.

theorem Conjectures.Cuts.Cut643978e937bf27accf3b41b3
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      (0 : ℝ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 hxlo hxhi
  exact ⟨h₁ x1 hxlo hxhi, h₂ x1 hxlo hxhi⟩
