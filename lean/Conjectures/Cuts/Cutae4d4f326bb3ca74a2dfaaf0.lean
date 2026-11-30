import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-241780a29f83aaac4260f079`: negate both sides and isolate the sign-flip step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4 < x5` with `x5 - x4` even, whose four-factor radical is below `x5 ^ 2`,
satisfies the distributed bound `2 * log x5 - log rad - x1 * log rad ≤ x3`.

Two independent closed premises are isolated.

* `h₁` (negated form): the same family of pairs satisfies the equivalent bound
  `-x3 ≤ log rad + x1 * log rad - 2 * log x5`, with both sides negated and the inequality
  reversed.  This carries all the analytic content.
* `h₂` (negation flip): for reals `A`, `B`, `C`, the inequality `A - B ≤ C` implies
  `-C ≤ B - A`.  This is a purely algebraic step.

The bridge flips signs.
-/

-- child 1 zh: 负值形式：同一族互素对满足 −x3 ≤ log(rad) + x1·log(rad) − 2·log(x5)。
-- child 1 en: Negated form: the same family of coprime pairs satisfies -x3 ≤ log(rad) + x1*log(rad) - 2*log(x5).
-- child 2 zh: 负值翻转：对实数 A、B、C，A − B ≤ C 蕴含 −C ≤ B − A。
-- child 2 en: Negation flip: for reals A, B, C, A - B ≤ C implies -C ≤ B - A.

theorem Conjectures.Cuts.Cutae4d4f326bb3ca74a2dfaaf0
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → -x3 ≤ Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x1 * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) - (2 : ℝ) * Real.log ↑x5)
    (_h₂ : ∀ (A B C : ℝ), A - B ≤ C → -C ≤ B - A) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (2 : ℝ) * Real.log ↑x5 - Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) - x1 * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) ≤ x3) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hcop hev hrad => ?_⟩
  have hneg := hcore x4 x5 h4 h45 hcop hev hrad
  linarith
