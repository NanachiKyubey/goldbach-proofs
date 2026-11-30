import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-d36b4834f1dc79f82e95eaed`: move every term to the left and isolate the
rearrangement step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4 < x5` with `x5 - x4` even, whose four-factor radical is below `x5 ^ 2`,
satisfies the half-logarithmic bound `2 * log x5 ≤ (1 + x1) * log rad + x3`.

Two independent closed premises are isolated.

* `h₁` (difference form): the same family of pairs satisfies the equivalent bound
  `2 * log x5 - (1 + x1) * log rad ≤ x3`.  This carries all the analytic content.
* `h₂` (restoring a difference): for reals `A`, `B`, `C`, the inequality `A - B ≤ C` implies
  `A ≤ B + C`.  This is a purely algebraic step.

The bridge restores the right-hand side.
-/

-- child 1 zh: 差值形式：同一族互素对满足 2·log(x5) − (1+x1)·log(rad) ≤ x3。
-- child 1 en: Difference form: the same family of coprime pairs satisfies 2*log(x5) - (1+x1)*log(rad) ≤ x3.
-- child 2 zh: 差值还原：对实数 A、B、C，A − B ≤ C 蕴含 A ≤ B + C。
-- child 2 en: Restoring a difference: for reals A, B, C, A - B ≤ C implies A ≤ B + C.

theorem Conjectures.Cuts.Cut57872adbd04df915799709c8
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (2 : ℝ) * Real.log ↑x5 - ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) ≤ x3)
    (h₂ : ∀ (A B C : ℝ), A - B ≤ C → A ≤ B + C) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (2 : ℝ) * Real.log ↑x5 ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hcop hev hrad => ?_⟩
  exact h₂ _ _ _ (hcore x4 x5 h4 h45 hcop hev hrad)
