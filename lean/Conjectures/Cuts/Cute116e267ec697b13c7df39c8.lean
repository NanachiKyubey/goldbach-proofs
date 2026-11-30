import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-604568be0b93331b41141a24`: divide by the radical power and isolate the
clearing step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4`, `0 < x5` satisfies the multiplicative bound
`x4 + x5 ≤ rad ^ (1 + x1) * exp x3`, where `rad` is the radical of `x4 * x5 * (x4 + x5)`.

Two independent closed premises are isolated.

* `h₁` (division form): the same family of pairs satisfies the equivalent bound
  `(x4 + x5) / rad ^ (1 + x1) ≤ exp x3`.  This carries all the analytic content.
* `h₂` (clearing a positive denominator): for reals `S`, `R`, `e`, `C` with `0 < R`, the inequality
  `S / R ^ e ≤ exp C` implies `S ≤ R ^ e * exp C`.  This is a purely algebraic step.

The bridge clears the denominator; the radical is positive since it is at least one.
-/

-- child 1 zh: 除法形式：同一族互素对满足 (x4+x5) / rad^(1+x1) ≤ exp(x3)。
-- child 1 en: Division form: the same family of coprime pairs satisfies (x4+x5) / rad^(1+x1) ≤ exp(x3).
-- child 2 zh: 除法还原：对实数 S、R、e、C，若 0 < R，则 S / R^e ≤ exp(C) 蕴含 S ≤ R^e · exp(C)。
-- child 2 en: Clearing a positive denominator: for reals S, R, e, C with 0 < R, S / R^e ≤ exp(C) implies S ≤ R^e * exp(C).

theorem Conjectures.Cuts.Cute116e267ec697b13c7df39c8
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4.Coprime x5 → (↑(x4 + x5) : ℝ) / (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ ((1 : ℝ) + x1) ≤ Real.exp x3)
    (h₂ : ∀ (S R e C : ℝ), (0 : ℝ) < R → S / R ^ e ≤ Real.exp C → S ≤ R ^ e * Real.exp C) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4.Coprime x5 → ↑(x4 + x5) ≤ ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ ((1 : ℝ) + x1) * Real.exp x3) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h5 hcop => ?_⟩
  have hrad1 : (1 : ℕ) ≤ (x4 * x5 * (x4 + x5)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hradpos : (0 : ℝ) < ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) := by
    exact_mod_cast (show 0 < (x4 * x5 * (x4 + x5)).primeFactors.prod id by omega)
  exact h₂ _ _ _ _ hradpos (hcore x4 x5 h4 h5 hcop)
