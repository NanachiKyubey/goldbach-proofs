import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-7fb11455e7f7e6876da2d0b5`: move every term to one side as a nonnegativity
statement and isolate the rearrangement step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4 < x5` with `x5 - x4` even, whose four-factor radical is below `x5 ^ 2`,
satisfies the negated bound `-x3 ≤ log rad + x1 * log rad - 2 * log x5`.

Two independent closed premises are isolated.

* `h₁` (nonnegativity form): the same family of pairs satisfies the equivalent statement
  `0 ≤ log rad + x1 * log rad - 2 * log x5 + x3`.  This carries all the analytic content.
* `h₂` (restoring a nonnegativity statement): for reals `A`, `B`, `C`, the inequality
  `0 ≤ A - B + C` implies `-C ≤ A - B`.  This is a purely algebraic step.

The bridge moves the constant back to the left.
-/

-- child 1 zh: 非负形式：同一族互素对满足 0 ≤ log(rad) + x1·log(rad) − 2·log(x5) + x3。
-- child 1 en: Nonnegativity form: the same family of coprime pairs satisfies 0 ≤ log(rad) + x1*log(rad) - 2*log(x5) + x3.
-- child 2 zh: 非负还原：对实数 A、B、C，0 ≤ A − B + C 蕴含 −C ≤ A − B。
-- child 2 en: Restoring a nonnegativity statement: for reals A, B, C, 0 ≤ A - B + C implies -C ≤ A - B.

theorem Conjectures.Cuts.Cutc83d6169502b9ddaa356c989
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (0 : ℝ) ≤ Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x1 * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) - (2 : ℝ) * Real.log ↑x5 + x3)
    (h₂ : ∀ (A B C : ℝ), (0 : ℝ) ≤ A - B + C → -C ≤ A - B) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → -x3 ≤ Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x1 * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) - (2 : ℝ) * Real.log ↑x5) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hcop hev hrad => ?_⟩
  exact h₂ _ _ _ (hcore x4 x5 h4 h45 hcop hev hrad)
