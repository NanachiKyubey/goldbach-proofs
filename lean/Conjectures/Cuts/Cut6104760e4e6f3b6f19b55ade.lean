import Mathlib

/-!
Cut of `L-joshi-abc-cut-925c3f99df009e7b9562a60e`: move every term to the left and isolate the
rearrangement step.

The parent asks for a real constant `x1` such that every positive natural `x2`, whose successor
`1 + x2` and maximum carry large square divisors, satisfies the logarithmic bound
`log (16 * (1 + x2 + x2 ^ 2)) / 2 ≤ (15/8) * log rad + x1`, where `rad` is the radical of
`x2 * (1 + x2)`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family satisfies the equivalent bound
  `log (16 * (1 + x2 + x2 ^ 2)) / 2 - (15/8) * log rad ≤ x1`.  This carries all the analytic
  content.
* `h₂` (restoring a difference): for reals `A`, `B`, `C`, the inequality `A - B ≤ C` implies
  `A ≤ B + C`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：同一族正整数满足 log(16·(1+x2+x2²))/2 − (15/8)·log(rad) ≤ x1。
-- child 1 en: Difference form: the same family of positive naturals satisfies log(16*(1+x2+x2^2))/2 - (15/8)*log(rad) ≤ x1.
-- child 2 zh: 差值还原：对实数 A、B、C，A − B ≤ C 蕴含 A ≤ B + C。
-- child 2 en: Restoring a difference: for reals A, B, C, A - B ≤ C implies A ≤ B + C.

theorem Conjectures.Cuts.Cut6104760e4e6f3b6f19b55ade
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 : ℕ), (0 : ℕ) < x2 → (∃ (x4 : ℕ), x4 ^ (2 : ℕ) ∣ (1 : ℕ) + x2 ∧ ((1 : ℕ) + x2) ^ (7 : ℕ) < x4 ^ (30 : ℕ)) → (∃ (x5 : ℕ), x5 ^ (2 : ℕ) ∣ Max.max (1 : ℕ) x2 ∧ Max.max (1 : ℕ) x2 ^ (7 : ℕ) < x5 ^ (30 : ℕ)) → Real.log ((16 : ℝ) * ((1 : ℝ) + ↑x2 + ↑x2 ^ (2 : ℕ))) / (2 : ℝ) - (15 / 8 : ℝ) * Real.log ↑(((1 : ℕ) * x2 * ((1 : ℕ) + x2)).primeFactors.prod id) ≤ x1)
    (h₂ : ∀ (A B C : ℝ), A - B ≤ C → A ≤ B + C) :
    (∃ (x1 : ℝ), ∀ (x2 : ℕ), (0 : ℕ) < x2 → (∃ (x4 : ℕ), x4 ^ (2 : ℕ) ∣ (1 : ℕ) + x2 ∧ ((1 : ℕ) + x2) ^ (7 : ℕ) < x4 ^ (30 : ℕ)) → (∃ (x5 : ℕ), x5 ^ (2 : ℕ) ∣ Max.max (1 : ℕ) x2 ∧ Max.max (1 : ℕ) x2 ^ (7 : ℕ) < x5 ^ (30 : ℕ)) → Real.log ((16 : ℝ) * ((1 : ℝ) + ↑x2 + ↑x2 ^ (2 : ℕ))) / (2 : ℝ) ≤ (15 / 8 : ℝ) * Real.log ↑(((1 : ℕ) * x2 * ((1 : ℕ) + x2)).primeFactors.prod id) + x1) := by
  obtain ⟨x1, hcore⟩ := h₁
  refine ⟨x1, fun x2 hx2 hx4 hx5 => ?_⟩
  exact h₂ _ _ _ (hcore x2 hx2 hx4 hx5)
