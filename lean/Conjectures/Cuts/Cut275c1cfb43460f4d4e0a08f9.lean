import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Cut of `L-joshi-abc-cut-5085d0bdd92e092fc1b4ec87`: pass to the multiplicative form and isolate the
logarithm step.

The parent asks, for every positive real exponent `x1`, for a real constant `x3` such that every
coprime pair `0 < x4`, `0 < x5` satisfies the logarithmic height bound
`log (x4 + x5) ≤ (1 + x1) * log rad + x3`, where `rad` is the radical of `x4 * x5 * (x4 + x5)`.

Two independent closed premises are isolated.

* `h₁` (multiplicative form): the same family of pairs satisfies the equivalent bound
  `x4 + x5 ≤ rad ^ (1 + x1) * exp x3`.  This is the standard multiplicative shape of the abc
  inequality and carries all the analytic content.
* `h₂` (logarithm of a product bound): for positive reals `S`, `R` and any real `C`, the inequality
  `S ≤ R * exp C` implies `log S ≤ log R + C`.  This is a purely algebraic step.

The bridge takes the logarithm of the multiplicative bound and folds the power out of the radical.
-/

-- child 1 zh: 乘法形式：同一族互素对满足 x4 + x5 ≤ rad^(1+x1) · exp(x3)。
-- child 1 en: Multiplicative form: the same family of coprime pairs satisfies x4 + x5 ≤ rad^(1+x1) * exp(x3).
-- child 2 zh: 乘积界取对数：对正实数 S、R 与任意实数 C，S ≤ R · exp(C) 蕴含 log S ≤ log R + C。
-- child 2 en: Logarithm of a product bound: for positive reals S, R and any real C, S ≤ R * exp(C) implies log S ≤ log R + C.

theorem Conjectures.Cuts.Cut275c1cfb43460f4d4e0a08f9
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4.Coprime x5 → ((x4 + x5 : ℕ) : ℝ) ≤ (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ ((1 : ℝ) + x1) * Real.exp x3)
    (h₂ : ∀ (S R C : ℝ), (0 : ℝ) < S → (0 : ℝ) < R → S ≤ R * Real.exp C → Real.log S ≤ Real.log R + C) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4.Coprime x5 → Real.log ↑(x4 + x5) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) + x3) := by
  intro x1 hx1
  obtain ⟨x3, hmul⟩ := h₁ x1 hx1
  refine ⟨x3, fun x4 x5 h4 h5 hcop => ?_⟩
  have hrad1 : (1 : ℕ) ≤ (x4 * x5 * (x4 + x5)).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hradpos : (0 : ℝ) < (↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) := by
    exact_mod_cast (show 0 < (x4 * x5 * (x4 + x5)).primeFactors.prod id by omega)
  have hS : (0 : ℝ) < ((x4 + x5 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x4 + x5 by omega)
  have hprod : (0 : ℝ) < ((↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ ((1 : ℝ) + x1)) :=
    Real.rpow_pos_of_pos hradpos _
  have hlog := h₂ ((x4 + x5 : ℕ) : ℝ) ((↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) : ℝ) ^ ((1 : ℝ) + x1)) x3 hS hprod (hmul x4 x5 h4 h5 hcop)
  rw [Real.log_rpow hradpos] at hlog
  exact hlog
