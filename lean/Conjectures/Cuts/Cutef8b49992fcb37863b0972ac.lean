import Mathlib

/-!
Cut of L-goldbach-mertens-mid-range-bjv16.

Parent: on exp 10 < x <= 10^12 the reciprocal-prime sum is pinned between
log log x + M0 - 2.964e-6/log x and log log x + M0 + 2/(sqrt x log x).

Two premises of different nature, neither implying the parent:

* child 1 bundles the two independent inputs: (a) the explicit Chebyshev
  bound for theta on the same range, coming from an explicit zero-free
  region, and (b) the numerical value of the sum at the base point exp 10.
* child 2 is the Abel-summation transfer: those two inputs together give the
  pinned interval at every x in the range.

Parent = child 2 applied to child 1.
-/

-- child 1 zh: 显式 theta 界（区间内）+ 基点 exp 10 处倒素数和的值。
-- child 1 en: The explicit theta bound on the range together with the reciprocal-prime sum at the base point exp 10.
-- child 2 zh: 由这两个输入经 Abel 分部求和得到父题的上下界。
-- child 2 en: Abel summation turns those two inputs into the pinned interval of the parent.

theorem Conjectures.Cuts.Cutef8b49992fcb37863b0972ac
    (h₁ : (∀ t : ℝ, Real.exp 10 < t → t ≤ (10 : ℝ) ^ 12 → |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ (2.964e-6 : ℝ) * t / Real.log t) ∧ (|(∑ p ∈ (Finset.range (Nat.ceil (Real.exp 10))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log (Real.exp 10)) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))))| ≤ (1.614e-3 : ℝ)))
    (h₂ : (∀ t : ℝ, Real.exp 10 < t → t ≤ (10 : ℝ) ^ 12 → |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ (2.964e-6 : ℝ) * t / Real.log t) → (|(∑ p ∈ (Finset.range (Nat.ceil (Real.exp 10))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log (Real.exp 10)) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))))| ≤ (1.614e-3 : ℝ)) → ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → (Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) ∧ ((∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) + 2 / (Real.sqrt x * Real.log x))) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x)) :=
  h₂ h₁.1 h₁.2
