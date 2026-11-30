import Mathlib

/-!
Cut of L-goldbach-mertens-mid-range-bjv16 by splitting the range at 10^6.

Existing cuts split the parent into its lower and upper halves, or into an
explicit theta input plus an Abel summation transfer from the base point exp 10.
This cut separates the two regimes by size instead:

* child 1 covers exp 10 < x <= 10^6. There are fewer than 80000 primes in this
  range, so the two-sided bound is within reach of the same grid-certificate
  technique that proves the verified small-range certificate
  Conjectures.Goldbach.MertensSmallRangeCert up to exp 10.
* child 2 covers 10^6 < x <= 10^12, where a certificate over primes is out of
  scope and an analytic argument is needed: explicit Chebyshev bounds of
  square-root quality below 10^19 (for instance Buethe 2018) integrated from x
  to infinity through the Abel summation bridge, as in BJV22
  (arXiv 2207.09452, Lemma 16).

The parent follows by a case split on x <= 10^6.
-/

-- child 1 zh: 在 exp(10) < x ≤ 10^6 上证明中段 Mertens 双侧界（可用有限网格认证）。
-- child 1 en: Prove the two-sided mid-range Mertens bound for exp(10) < x ≤ 10^6, a range open to grid certification.
-- child 2 zh: 在 10^6 < x ≤ 10^12 上证明同一双侧界（需显式切比雪夫界与分部求和）。
-- child 2 en: Prove the same two-sided bound for 10^6 < x ≤ 10^12, using explicit Chebyshev bounds and summation by parts.

theorem Conjectures.Cuts.Cut55d8adeb40f720cd3bffcaad
    (hLow : let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 6 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x))
    (hHigh : let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, (10 : ℝ) ^ 6 < x → x ≤ (10 : ℝ) ^ 12 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x)) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x)) := by
  intro M0 x hx₁ hx₂
  by_cases hx : x ≤ (10 : ℝ) ^ 6
  · exact hLow x hx₁ hx
  · exact hHigh x (lt_of_not_ge hx) hx₂
