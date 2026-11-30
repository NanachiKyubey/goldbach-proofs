import Mathlib

/-!
Cut of `L-joshi-abc-cut-875718dd8472cab4909da73e`: move every term to the left and isolate the
rearrangement step.

The parent asks for a real constant `x1` such that every coprime pair `0 < x2`, `0 < x3` with
`x2 ≠ 1` satisfies the logarithmic bound `log (x2 + x3) ≤ 2 * log rad + x1`, where `rad` is the
radical of `x2 * x3 * (x2 + x3)`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family satisfies the equivalent bound
  `log (x2 + x3) - 2 * log rad ≤ x1`.  This carries all the analytic content.
* `h₂` (restoring a difference): for reals `A`, `B`, `C`, the inequality `A - B ≤ C` implies
  `A ≤ B + C`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：同一族互素对满足 log(x2+x3) − 2·log(rad) ≤ x1。
-- child 1 en: Difference form: the same family of coprime pairs satisfies log(x2+x3) - 2*log(rad) ≤ x1.
-- child 2 zh: 差值还原：对实数 A、B、C，A − B ≤ C 蕴含 A ≤ B + C。
-- child 2 en: Restoring a difference: for reals A, B, C, A - B ≤ C implies A ≤ B + C.

theorem Conjectures.Cuts.Cut1bb288b77dda2b1d0787a437
    (h₁ : ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2 ≠ (1 : ℕ) → x2.Coprime x3 → Real.log (↑x2 + ↑x3) - (2 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) ≤ x1)
    (h₂ : ∀ (A B C : ℝ), A - B ≤ C → A ≤ B + C) :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2 ≠ (1 : ℕ) → x2.Coprime x3 → Real.log (↑x2 + ↑x3) ≤ (2 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  obtain ⟨x1, hcore⟩ := h₁
  refine ⟨x1, fun x2 x3 h2 h3 hne hcop => ?_⟩
  exact h₂ _ _ _ (hcore x2 x3 h2 h3 hne hcop)
