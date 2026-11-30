import Mathlib

/-!
Cut of `L-joshi-abc-cut-c9781d1809f860fa769772cb`: move the right-hand side to the left and isolate
the rearrangement step.

The parent asks for a positive real `x1` and a natural threshold `x2` such that every coprime pair
`0 < x3 < x4` with `x3 ≠ 1` and large sum, whose three-factor radical is below `x3 + x4`,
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

theorem Conjectures.Cuts.Cut66d29791f4a113cb32ce547a
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), (0 : ℕ) < x3 → x3 < x4 → x3 ≠ (1 : ℕ) → x3.Coprime x4 → x2 ≤ x3 + x4 → x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id < x3 + x4 → (↑x3 + ↑x4) - x1 * (↑(x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id) : ℝ) ^ (2 : ℕ) ≤ (0 : ℝ))
    (h₂ : ∀ (A B : ℝ), A - B ≤ (0 : ℝ) → A ≤ B) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), (0 : ℕ) < x3 → x3 < x4 → x3 ≠ (1 : ℕ) → x3.Coprime x4 → x2 ≤ x3 + x4 → x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id < x3 + x4 → ↑x3 + ↑x4 ≤ x1 * ↑(x3.primeFactors.prod id * x4.primeFactors.prod id * (x3 + x4).primeFactors.prod id) ^ (2 : ℕ)) := by
  obtain ⟨x1, hx1, x2, hcore⟩ := h₁
  refine ⟨x1, hx1, x2, fun x3 x4 h3 h34 hne hcop hx2 hrad => ?_⟩
  exact h₂ _ _ (hcore x3 x4 h3 h34 hne hcop hx2 hrad)
