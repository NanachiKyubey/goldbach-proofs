import Mathlib

/-!
Cut of `L-joshi-abc-cut-1a4c18dc22328887bc9c78bf`: double both sides and isolate the halving step.

The parent asks for a real exponent `x1 > 1`, a real constant `x2 > 0` and a natural threshold `x3`
such that every coprime pair `0 < x4 < x5` with large sum, whose three-factor radical is below
`x4 + x5`, satisfies the logarithmic bound `log (x4 + x5) ≤ log x2 + x1 * log rad`.

Two independent closed premises are isolated.

* `h₁` (doubled form): the same family of pairs satisfies the equivalent bound
  `2 * log (x4 + x5) ≤ 2 * log x2 + (2 * x1) * log rad`.  This carries all the analytic content.
* `h₂` (halving a doubled inequality): for reals `A`, `B`, `e`, `L`, the inequality
  `2 * A ≤ 2 * B + (2 * e) * L` implies `A ≤ B + e * L`.  This is a purely algebraic step.

The bridge halves both sides.
-/

-- child 1 zh: 倍式：同一族互素对满足 2·log(x4+x5) ≤ 2·log(x2) + (2·x1)·log(rad)。
-- child 1 en: Doubled form: the same family of coprime pairs satisfies 2*log(x4+x5) ≤ 2*log(x2) + (2*x1)*log(rad).
-- child 2 zh: 倍式折半：对实数 A、B、e、L，2A ≤ 2B + (2e)·L 蕴含 A ≤ B + e·L。
-- child 2 en: Halving a doubled inequality: for reals A, B, e, L, 2A ≤ 2B + (2e)*L implies A ≤ B + e*L.

theorem Conjectures.Cuts.Cut78d714372e990f08a3df29b6
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → (2 : ℝ) * Real.log (↑x4 + ↑x5) ≤ (2 : ℝ) * Real.log x2 + ((2 : ℝ) * x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id))
    (h₂ : ∀ (A B e L : ℝ), (2 : ℝ) * A ≤ (2 : ℝ) * B + ((2 : ℝ) * e) * L → A ≤ B + e * L) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → Real.log (↑x4 + ↑x5) ≤ Real.log x2 + x1 * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id)) := by
  obtain ⟨x1, x2, hx1, hx2, x3, hcore⟩ := h₁
  refine ⟨x1, x2, hx1, hx2, x3, fun x4 x5 h4 h45 hcop hx3 hbig hrad => ?_⟩
  exact h₂ _ _ _ _ (hcore x4 x5 h4 h45 hcop hx3 hbig hrad)
