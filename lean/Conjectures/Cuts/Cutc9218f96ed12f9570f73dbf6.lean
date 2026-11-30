import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-0930aede3b89b03e617e23c0`: take the logarithm of the square-root bound and
isolate the exponentiation step.

The parent asks, for every positive real exponent `x1`, for a natural threshold `x3` beyond which
every coprime pair `0 < x4 < x5` in the balanced range `x5 ≤ 2 * x4` with `x5 - x4` odd, whose
four-factor radical is below `x5 ^ 2`, satisfies the square-root bound
`x5 ≤ rad ^ ((1 + x1) / 2)`.

Two independent closed premises are isolated.

* `h₁` (logarithmic form): the same family of pairs satisfies the equivalent bound
  `log x5 ≤ ((1 + x1) / 2) * log rad`.  This carries all the analytic content.
* `h₂` (exponentiating a logarithmic power bound): for a positive real `y`, a real `r ≥ 1` and any
  real `e`, the inequality `log y ≤ e * log r` implies `y ≤ r ^ e`.  This is a purely algebraic step.

The bridge exponentiates the logarithmic bound.
-/

-- child 1 zh: 对数形式（平衡区间）：同一族互素对满足 log(x5) ≤ ((1+x1)/2)·log(rad)。
-- child 1 en: Logarithmic form (balanced range): the same family of coprime pairs satisfies log(x5) ≤ ((1+x1)/2)*log(rad).
-- child 2 zh: 对数幂还原：对正实数 y、实数 r ≥ 1 与任意实指数 e，log(y) ≤ e·log(r) 蕴含 y ≤ r^e。
-- child 2 en: Exponentiating a logarithmic power bound: for a positive real y, a real r ≥ 1 and any real e, log(y) ≤ e*log(r) implies y ≤ r^e.

theorem Conjectures.Cuts.Cutc9218f96ed12f9570f73dbf6
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x3 ≤ x5 → x5 ≤ (2 : ℕ) * x4 → x4.Coprime x5 → Odd (x5 - x4) → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log (x5 : ℝ) ≤ (((1 : ℝ) + x1) / (2 : ℝ)) * Real.log ↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id))
    (h₂ : ∀ (y r e : ℝ), (0 : ℝ) < y → (1 : ℝ) ≤ r → Real.log y ≤ e * Real.log r → y ≤ r ^ e) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x3 ≤ x5 → x5 ≤ (2 : ℕ) * x4 → x4.Coprime x5 → Odd (x5 - x4) → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → (↑x5 : ℝ) ≤ (↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) := by
  intro x1 hx1
  obtain ⟨x3, hcore⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h45 hx3 hx5 hcop hodd hrad => ?_⟩
  have hrad1 : (1 : ℕ) ≤ (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hx5pos : (0 : ℝ) < (x5 : ℝ) := by exact_mod_cast (show 0 < x5 by omega)
  exact h₂ _ _ _ hx5pos (by exact_mod_cast hrad1) (hcore x4 x5 h4 h45 hx3 hx5 hcop hodd hrad)
