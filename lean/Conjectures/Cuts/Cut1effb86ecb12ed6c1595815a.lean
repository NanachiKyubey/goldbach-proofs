import Mathlib

/-!
Cut of `L-joshi-abc-cut-1c13cb89bb71afebf7e2d448`: move every term to the left and isolate the
rearrangement step.

The parent asks for a real constant `x1` such that every positive natural `x2` satisfies the
logarithmic bound `log (1 + x2) ≤ 2 * log rad + x1`, where `rad` is the radical of
`x2 * (1 + x2)`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family satisfies the equivalent bound
  `log (1 + x2) - 2 * log rad ≤ x1`.  This carries all the analytic content.
* `h₂` (restoring a difference): for reals `A`, `B`, `C`, the inequality `A - B ≤ C` implies
  `A ≤ B + C`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：每个正自然数 x2 满足 log(1+x2) − 2·log(rad) ≤ x1。
-- child 1 en: Difference form: every positive natural x2 satisfies log(1+x2) - 2*log(rad) ≤ x1.
-- child 2 zh: 差值还原：对实数 A、B、C，A − B ≤ C 蕴含 A ≤ B + C。
-- child 2 en: Restoring a difference: for reals A, B, C, A - B ≤ C implies A ≤ B + C.

theorem Conjectures.Cuts.Cut1effb86ecb12ed6c1595815a
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 : ℕ), (0 : ℕ) < x2 → Real.log ((1 : ℝ) + ↑x2) - (2 : ℝ) * Real.log ↑(((1 : ℕ) * x2 * ((1 : ℕ) + x2)).primeFactors.prod id) ≤ x1)
    (h₂ : ∀ (A B C : ℝ), A - B ≤ C → A ≤ B + C) :
    (∃ (x1 : ℝ), ∀ (x2 : ℕ), (0 : ℕ) < x2 → Real.log ((1 : ℝ) + ↑x2) ≤ (2 : ℝ) * Real.log ↑(((1 : ℕ) * x2 * ((1 : ℕ) + x2)).primeFactors.prod id) + x1) := by
  obtain ⟨x1, hcore⟩ := h₁
  refine ⟨x1, fun x2 hx2 => ?_⟩
  exact h₂ _ _ _ (hcore x2 hx2)
