import Mathlib

/-!
Cut of `L-joshi-abc-cut-7809182994e9993747444a37`: pass to the logarithmic form and isolate the
exponentiation step.

The parent asks for a real exponent `x1 > 1`, a real constant `x2 > 0` and a natural threshold `x3`
such that every coprime pair `0 < x4 < x5` with `x4 + x5 > 10^6`, whose three-factor radical is
below `x4 + x5`, satisfies the multiplicative bound `x4 + x5 ≤ x2 * rad ^ x1`.

Two independent closed premises are isolated.

* `h₁` (logarithmic form): the same family of pairs satisfies the equivalent logarithmic bound
  `log (x4 + x5) ≤ log x2 + x1 * log rad`.  This carries all the analytic content.
* `h₂` (exponentiation of a logarithmic bound): for positive reals `S`, `K`, `R` and any real `e`,
  the inequality `log S ≤ log K + e * log R` implies `S ≤ K * R ^ e`.  This is a purely algebraic
  step: exponentiate both sides and fold the power out of the logarithm.

The bridge exponentiates the logarithmic bound.
-/

-- child 1 zh: 对数形式：同一族互素对满足 log(x4 + x5) ≤ log(x2) + x1 · log(rad)。
-- child 1 en: Logarithmic form: the same family of coprime pairs satisfies log(x4 + x5) ≤ log(x2) + x1 * log(rad).
-- child 2 zh: 对数界指数化：对正实数 S、K、R 与任意实数 e，log S ≤ log K + e·log R 蕴含 S ≤ K · R^e。
-- child 2 en: Exponentiation of a logarithmic bound: for positive reals S, K, R and any real e, log S ≤ log K + e*log R implies S ≤ K * R^e.

theorem Conjectures.Cuts.Cuta829c742c43faba696dbd62f
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → Real.log (↑x4 + ↑x5) ≤ Real.log x2 + x1 * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id))
    (h₂ : ∀ (S K e R : ℝ), (0 : ℝ) < S → (0 : ℝ) < K → (0 : ℝ) < R → Real.log S ≤ Real.log K + e * Real.log R → S ≤ K * R ^ e) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (1000000 : ℕ) < x4 + x5 → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) := by
  obtain ⟨x1, x2, hx1, hx2, x3, hlog⟩ := h₁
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
  have hradpos : (0 : ℝ) < ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) := by
    exact_mod_cast (show 0 < x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id by omega)
  have hS : (0 : ℝ) < ↑x4 + ↑x5 := by positivity
  exact h₂ (↑x4 + ↑x5) x2 x1 ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) hS hx2 hradpos (hlog x4 x5 h4 h45 hcop hx3 hbig hrad)
