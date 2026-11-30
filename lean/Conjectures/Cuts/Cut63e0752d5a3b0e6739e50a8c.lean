import Mathlib

/-!
# Cut of `L-goldbach-cut-b3b941e870d78b9f73bbe9f9`

The frozen child is a conjunction: the Chebyshev ψ upper bound on `[10^10, 10^19]`
together with the redundant condition `10^10 ≤ x1`.  We split the conjunction into its
two components and reassemble them.
-/

-- child 1 zh: 在 [10^10, 10^19] 上证明 Chebyshev ψ 的上界 ψ(x1) − x1 ≤ 0.94√x1。
-- child 1 en: Prove the Chebyshev psi upper bound psi(x1) - x1 <= 0.94 sqrt(x1) on [10^10, 10^19].
-- child 2 zh: 由 10^10 ≤ x1 直接得到的冗余条件。
-- child 2 en: The redundant condition 10^10 <= x1, already implied by the first hypothesis.

theorem Conjectures.Cuts.Cut63e0752d5a3b0e6739e50a8c
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      (10 : ℝ) ^ (10 : ℕ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1 := by
  intro x1 hxlo hxhi
  exact ⟨h₁ x1 hxlo hxhi, h₂ x1 hxlo hxhi⟩
