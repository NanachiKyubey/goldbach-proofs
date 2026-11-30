import Mathlib

/-!
Cut of `L-joshi-abc-cut-13c35d0048d24f50068ba08d`: fold the doubled coefficient into the logarithm's
argument and isolate that step.

The parent asks for a real exponent `x1 > 1`, a real constant `x2 > 0` and a natural threshold `x3`
such that every coprime pair `0 < x4 < x5` with large sum, whose three-factor radical is below
`x4 + x5`, satisfies the doubled bound `2 * log (x4 + x5) ≤ 2 * log x2 + (2 * x1) * log rad`.

Two independent closed premises are isolated.

* `h₁` (folded-coefficient form): the same family of pairs satisfies the equivalent bound
  `2 * log (x4 + x5) ≤ 2 * log x2 + x1 * log (rad ^ 2)`, with the factor 2 moved inside the
  logarithm's argument.  This carries all the analytic content.
* `h₂` (coefficient into the logarithm): for a real `e` and a natural `r ≥ 1`, the identity
  `(2 * e) * log r = e * log (r ^ 2)` holds.  This is a purely algebraic step.

The bridge moves the coefficient out of the argument.
-/

-- child 1 zh: 系数内移形式：同一族互素对满足 2·log(x4+x5) ≤ 2·log(x2) + x1·log(rad²)。
-- child 1 en: Folded-coefficient form: the same family of coprime pairs satisfies 2*log(x4+x5) ≤ 2*log(x2) + x1*log(rad^2).
-- child 2 zh: 系数内移：对实数 e 与自然数 r ≥ 1，(2e)·log(r) = e·log(r²)。
-- child 2 en: Coefficient into the logarithm: for a real e and a natural r ≥ 1, (2e)*log(r) = e*log(r^2).

theorem Conjectures.Cuts.Cute3bdb4fc5c62957913cd7af6
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → (2 : ℝ) * Real.log (↑x4 + ↑x5) ≤ (2 : ℝ) * Real.log x2 + x1 * Real.log (((x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ (2 : ℕ) : ℕ) : ℝ))
    (h₂ : ∀ (e : ℝ) (r : ℕ), (1 : ℕ) ≤ r → ((2 : ℝ) * e) * Real.log (r : ℝ) = e * Real.log ((r ^ (2 : ℕ) : ℕ) : ℝ)) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → (2 : ℝ) * Real.log (↑x4 + ↑x5) ≤ (2 : ℝ) * Real.log x2 + (2 : ℝ) * x1 * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id)) := by
  obtain ⟨x1, x2, hx1, hx2, x3, hcore⟩ := h₁
  refine ⟨x1, x2, hx1, hx2, x3, fun x4 x5 h4 h45 hcop hx3 hbig hrad => ?_⟩
  have h1 : (1 : ℕ) ≤ x4.primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have h2 : (1 : ℕ) ≤ x5.primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have h3 : (1 : ℕ) ≤ (x4 + x5).primeFactors.prod id :=
    Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))
  have hab : (1 : ℕ) ≤ x4.primeFactors.prod id * x5.primeFactors.prod id := by
    simpa using Nat.mul_le_mul h1 h2
  have hrad1 : (1 : ℕ) ≤ x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id :=
    hab.trans (le_mul_of_one_le_right (Nat.zero_le _) h3)
  have hfold := h₂ x1 (x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) hrad1
  rw [hfold]
  exact hcore x4 x5 h4 h45 hcop hx3 hbig hrad
