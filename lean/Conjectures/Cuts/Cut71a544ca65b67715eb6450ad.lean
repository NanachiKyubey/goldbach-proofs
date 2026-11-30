import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-aaaedde0f185e690627b803f`: unfold the logarithm of the square and isolate
that bookkeeping step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4 < x5` with `x5 - x4` even and `x5 < 3 * x4`, whose four-factor radical is
below `x5 ^ 2`, satisfies the logarithmic bound `log (x5 ^ 2) ≤ (1 + x1) * log rad + x3`.

Two independent closed premises are isolated.

* `h₁` (half-logarithmic form): the same family of pairs satisfies the equivalent bound
  `2 * log x5 ≤ (1 + x1) * log rad + x3`.  This carries all the analytic content.
* `h₂` (logarithm of a natural square): for a positive natural `v`, the identity
  `log (v ^ 2) = 2 * log v` holds.  This is a purely algebraic step.

The bridge rewrites the left-hand side of the goal with the identity and hands over to the first
premise.
-/

-- child 1 zh: 半对数形式（x5 < 3x4 情形）：同一族互素对满足 2·log(x5) ≤ (1+x1)·log(rad) + x3。
-- child 1 en: Half-logarithmic form (case x5 < 3*x4): the same family of coprime pairs satisfies 2*log(x5) ≤ (1+x1)*log(rad) + x3.
-- child 2 zh: 自然数平方的对数：对正自然数 v，log(v²) = 2·log(v)。
-- child 2 en: Logarithm of a natural square: for a positive natural v, log(v^2) = 2*log(v).

theorem Conjectures.Cuts.Cut71a544ca65b67715eb6450ad
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 < (3 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → (2 : ℝ) * Real.log (x5 : ℝ) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3)
    (h₂ : ∀ (v : ℕ), (0 : ℕ) < v → Real.log ((v ^ (2 : ℕ) : ℕ) : ℝ) = (2 : ℝ) * Real.log (v : ℝ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → x5 < (3 : ℕ) * x4 → (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hcop hev h3 hrad => ?_⟩
  have hx5 : (0 : ℕ) < x5 := by omega
  rw [h₂ x5 hx5]
  exact hcore x4 x5 h4 h45 hcop hev h3 hrad
