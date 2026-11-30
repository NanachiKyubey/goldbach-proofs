import Mathlib

/-!
Cut of `L-joshi-abc-cut-be2be5589f66e55794ccf82e`: move the right-hand side to the left and isolate
the rearrangement step.

The parent asks for a positive real `x1` and a natural threshold `x2` such that every coprime pair
`0 < x3 < x4` with large sum, whose three-factor radical and its square are both below `x3 + x4`,
satisfies the multiplicative bound `x3 + x4 ≤ x1 * rad ^ 2`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family satisfies the equivalent bound
  `(x3 + x4) - x1 * rad ^ 2 ≤ 0`.  This carries all the analytic content.
* `h₂` (restoring a zero difference): for reals `A`, `B`, the inequality `A - B ≤ 0` implies
  `A ≤ B`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：同一族互素对满足 (x3+x4) − x1·rad² ≤ 0。
-- child 1 en: Difference form: the same family of coprime pairs satisfies (x3+x4) - x1*rad^2 ≤ 0.
-- child 2 zh: 零差值还原：对实数 A、B，A − B ≤ 0 蕴含 A ≤ B。
-- child 2 en: Restoring a zero difference: for reals A, B, A - B ≤ 0 implies A ≤ B.

theorem Conjectures.Cuts.Cutce0044e5d97df92898e28214
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), (0 : ℕ) < x3 → x3 < x4 → x3.Coprime x4 → x2 ≤ x3 + x4 → (x3 * x4 * (x3 + x4)).primeFactors.prod id < x3 + x4 → (x3 * x4 * (x3 + x4)).primeFactors.prod id ^ (2 : ℕ) < x3 + x4 → (↑x3 + ↑x4) - x1 * (↑((x3 * x4 * (x3 + x4)).primeFactors.prod id) : ℝ) ^ (2 : ℕ) ≤ (0 : ℝ))
    (h₂ : ∀ (A B : ℝ), A - B ≤ (0 : ℝ) → A ≤ B) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), (0 : ℕ) < x3 → x3 < x4 → x3.Coprime x4 → x2 ≤ x3 + x4 → (x3 * x4 * (x3 + x4)).primeFactors.prod id < x3 + x4 → (x3 * x4 * (x3 + x4)).primeFactors.prod id ^ (2 : ℕ) < x3 + x4 → ↑x3 + ↑x4 ≤ x1 * ↑((x3 * x4 * (x3 + x4)).primeFactors.prod id) ^ (2 : ℕ)) := by
  obtain ⟨x1, hx1, x2, hcore⟩ := h₁
  refine ⟨x1, hx1, x2, fun x3 x4 h3 h34 hcop hx2 hrad hrad2 => ?_⟩
  exact h₂ _ _ (hcore x3 x4 h3 h34 hcop hx2 hrad hrad2)
