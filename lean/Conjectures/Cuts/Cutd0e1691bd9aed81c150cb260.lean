import Mathlib

-- child 1 zh: 下段 log x2 ≤ 2250 时该 Mertens 下界成立。
-- child 1 en: Lower segment, log x2 at most 2250.
-- child 2 zh: 上段 log x2 > 2250 时该 Mertens 下界成立。
-- child 2 en: Upper segment, log x2 above 2250.

theorem Conjectures.Cuts.Cutd0e1691bd9aed81c150cb260
    (H1 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → (1500 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (2250 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6)
    (H2 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → (1500 : ℝ) ≤ Real.log x2 → (2250 : ℝ) < Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → (1500 : ℝ) ≤ Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6) := by
  intro a1 x2 hExp hle hge
  by_cases hB : Real.log x2 ≤ (2250 : ℝ)
  · exact H1 x2 hExp hle hge hB
  · exact H2 x2 hExp hle hge (lt_of_not_ge hB)
