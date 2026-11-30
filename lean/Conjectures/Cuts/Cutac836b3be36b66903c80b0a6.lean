import Mathlib

/- Cut of L-goldbach-cut-3108449d1cfe2185ea7eb10e.

   The frozen target is a two-sided explicit Mertens estimate: on the window 10^15 < x <= 10^17
   the reciprocal-prime sum is trapped between log log x plus the Mertens constant minus
   2964e-9 / log x and the same quantity plus 6836e-9 / log x.  The cut separates the lower
   and the upper side.  In the literature the two sides are reached by different arguments
   (a Rosser-Schoenfeld type lower bound and a Dusart type upper bound), so each side is an
   independently attackable statement rather than a restatement of the other.

   child 1 zh: 窗口内倒数素数和的下界，误差项为 −2964e-9 / log x。
   child 1 en: Lower side: the reciprocal-prime sum stays above log log x plus the constant minus 2964e-9 / log x.

   child 2 zh: 同一窗口内倒数素数和的上界，误差项为 +6836e-9 / log x。
   child 2 en: Upper side: the same sum stays below log log x plus the constant plus 6836e-9 / log x. -/

theorem Conjectures.Cuts.Cutac836b3be36b66903c80b0a6
    (hp1 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (17 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5))
    (hp2 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (17 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (17 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  intro x1 x2 hx15 hx17
  exact ⟨hp1 x2 hx15 hx17, hp2 x2 hx15 hx17⟩