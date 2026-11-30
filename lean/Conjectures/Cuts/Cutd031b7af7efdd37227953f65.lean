import Mathlib
import Conjectures.JoshiAbc.FreyHullTransfer

/-!
Cut of `L-joshi-abc-cut-c584c0ea2218871f68e6d898`: move every term to the left and isolate the
rearrangement step.

The parent asks, for every prime `x1 ≥ 7`, for a real constant `x5` such that every coprime pair
`0 < x6`, `0 < x7` with radical below the sum satisfies the Frey-type logarithmic bound
`log (16 * (x6 ^ 2 + x6 * x7 + x7 ^ 2)) / 2 ≤ (1 + 4 * x1 / ((x1 - 3) * (x1 + 1))) * log rad + x5`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family satisfies the equivalent bound
  `log (16 * (x6 ^ 2 + x6 * x7 + x7 ^ 2)) / 2 - (1 + 4 * x1 / ((x1 - 3) * (x1 + 1))) * log rad ≤ x5`.
  This carries all the analytic content.
* `h₂` (restoring a difference): for reals `A`, `B`, `C`, the inequality `A - B ≤ C` implies
  `A ≤ B + C`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：同一族互素对满足 log(16·(x6²+x6·x7+x7²))/2 − (1+4·x1/((x1−3)(x1+1)))·log(rad) ≤ x5。
-- child 1 en: Difference form: the same family of coprime pairs satisfies log(16*(x6^2+x6*x7+x7^2))/2 - (1+4*x1/((x1-3)(x1+1)))*log(rad) ≤ x5.
-- child 2 zh: 差值还原：对实数 A、B、C，A − B ≤ C 蕴含 A ≤ B + C。
-- child 2 en: Restoring a difference: for reals A, B, C, A - B ≤ C implies A ≤ B + C.

theorem Conjectures.Cuts.Cutd031b7af7efdd37227953f65
    (h₁ : ∀ (x1 : ℕ), (6 : ℕ) < x1 → Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x5 : ℝ), ∀ (x6 x7 : ℕ), (0 : ℕ) < x6 → (0 : ℕ) < x7 → x6.Coprime x7 → (x6 * x7 * (x6 + x7)).primeFactors.prod id < x6 + x7 → Real.log ((16 : ℝ) * (↑x6 ^ (2 : ℕ) + ↑x6 * ↑x7 + ↑x7 ^ (2 : ℕ))) / (2 : ℝ) - ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x6 * x7 * (x6 + x7)).primeFactors.prod id) ≤ x5)
    (h₂ : ∀ (A B C : ℝ), A - B ≤ C → A ≤ B + C) :
    (∀ (x1 : ℕ), (6 : ℕ) < x1 → Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x5 : ℝ), ∀ (x6 x7 : ℕ), (0 : ℕ) < x6 → (0 : ℕ) < x7 → x6.Coprime x7 → (x6 * x7 * (x6 + x7)).primeFactors.prod id < x6 + x7 → Real.log ((16 : ℝ) * (↑x6 ^ (2 : ℕ) + ↑x6 * ↑x7 + ↑x7 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x6 * x7 * (x6 + x7)).primeFactors.prod id) + x5) := by
  intro x1 h6 hp h7
  obtain ⟨x5, hcore⟩ := h₁ x1 h6 hp h7
  refine ⟨x5, fun x6 x7 h6' h7' hcop hrad => ?_⟩
  exact h₂ _ _ _ (hcore x6 x7 h6' h7' hcop hrad)
