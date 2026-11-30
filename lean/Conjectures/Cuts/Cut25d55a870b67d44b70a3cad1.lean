import Mathlib

/-!
Cut of `L-joshi-abc-cut-1042cf0a17d3aa3c18a486b6`: move the right-hand side to the left and isolate
the rearrangement step.

The parent asks for a positive real `x1` and a natural threshold `x2` such that every natural
`x3 > 1` above the threshold, whose three-factor radical is below `1 + x3`, satisfies the
multiplicative bound `1 + x3 ≤ x1 * rad ^ 2`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family satisfies the equivalent bound
  `(1 + x3) - x1 * rad ^ 2 ≤ 0`.  This carries all the analytic content.
* `h₂` (restoring a zero difference): for reals `A`, `B`, the inequality `A - B ≤ 0` implies
  `A ≤ B`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：同一族正整数满足 (1+x3) − x1·rad² ≤ 0。
-- child 1 en: Difference form: the same family of positive naturals satisfies (1+x3) - x1*rad^2 ≤ 0.
-- child 2 zh: 零差值还原：对实数 A、B，A − B ≤ 0 蕴含 A ≤ B。
-- child 2 en: Restoring a zero difference: for reals A, B, A - B ≤ 0 implies A ≤ B.

theorem Conjectures.Cuts.Cut25d55a870b67d44b70a3cad1
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), (1 : ℕ) < x3 → x2 ≤ (1 : ℕ) + x3 → (Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id < (1 : ℕ) + x3 → ((1 : ℝ) + ↑x3) - x1 * (↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) : ℝ) ^ (2 : ℕ) ≤ (0 : ℝ))
    (h₂ : ∀ (A B : ℝ), A - B ≤ (0 : ℝ) → A ≤ B) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), (1 : ℕ) < x3 → x2 ≤ (1 : ℕ) + x3 → (Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id < (1 : ℕ) + x3 → (1 : ℝ) + ↑x3 ≤ x1 * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ)) := by
  obtain ⟨x1, hx1, x2, hcore⟩ := h₁
  refine ⟨x1, hx1, x2, fun x3 h3 hx2 hrad => ?_⟩
  exact h₂ _ _ (hcore x3 h3 hx2 hrad)
