import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-3d8d3d4fe15a63af0c68879d`: distribute the exponent coefficient and isolate
the refolding step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4 < x5` with `x5 - x4` even, whose four-factor radical is below `x5 ^ 2`,
satisfies the difference bound `2 * log x5 - (1 + x1) * log rad ≤ x3`.

Two independent closed premises are isolated.

* `h₁` (distributed form): the same family of pairs satisfies the equivalent bound
  `2 * log x5 - log rad - x1 * log rad ≤ x3`, with the coefficient `1 + x1` split across two
  terms.  This carries all the analytic content.
* `h₂` (refolding a distributed coefficient): for reals `A`, `L`, `e`, `C`, the inequality
  `A - L - e * L ≤ C` implies `A - (1 + e) * L ≤ C`.  This is a purely algebraic step.

The bridge refolds the coefficient.
-/

-- child 1 zh: 系数拆分形式：同一族互素对满足 2·log(x5) − log(rad) − x1·log(rad) ≤ x3。
-- child 1 en: Distributed form: the same family of coprime pairs satisfies 2*log(x5) - log(rad) - x1*log(rad) ≤ x3.
-- child 2 zh: 系数回折：对实数 A、L、e、C，A − L − e·L ≤ C 蕴含 A − (1+e)·L ≤ C。
-- child 2 en: Refolding a distributed coefficient: for reals A, L, e, C, A - L - e*L ≤ C implies A - (1+e)*L ≤ C.

theorem Conjectures.Cuts.Cut32a2972ed99afe0047d24089
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (2 : ℝ) * Real.log ↑x5 - Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) - x1 * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) ≤ x3)
    (h₂ : ∀ (A L e C : ℝ), A - L - e * L ≤ C → A - (1 + e) * L ≤ C) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (2 : ℝ) * Real.log ↑x5 - ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) ≤ x3) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hcop hev hrad => ?_⟩
  exact h₂ _ _ _ _ (hcore x4 x5 h4 h45 hcop hev hrad)
