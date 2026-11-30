import Mathlib

-- child 1 zh: 双侧估计的下侧半支：在 exp 10 < x 上，倒素数和至少为 log log x + M0 减去 2964e-9/log x，其中 M0 为欧拉-马歇罗尼常数加上素数级数。
-- child 1 en: Lower half of the two-sided estimate: for exp 10 < x the reciprocal-prime sum is at least log log x + M0 minus 2964e-9/log x, where M0 is the Euler-Mascheroni constant plus the prime series.
-- child 2 zh: 双侧估计的上侧半支：在 exp 10 < x 上，倒素数和至多为 log log x + M0 加上分段误差 Ehi（x > 10^12 时为 6836e-9/log x，否则为 2/(sqrt x log x)）。
-- child 2 en: Upper half of the two-sided estimate: for exp 10 < x the reciprocal-prime sum is at most log log x + M0 plus the piecewise error Ehi (6836e-9/log x when x > 10^12, otherwise 2/(sqrt x log x)).
-- Two independent directions of one two-sided estimate; their conjunction is the parent.

theorem Conjectures.Cuts.Cut7053881cfe740c35f2a3707e
    (h₁ : (have M0 : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p); have Elo : ℝ → ℝ := fun (x : ℝ) => 2964e-9 / Real.log x; ∀ (x : ℝ), Real.exp (10 : ℝ) < x → Real.log (Real.log x) + M0 - Elo x ≤ ∑ x6 ∈ Finset.range ⌈x⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6))
    (h₂ : (have M0 : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p); have Ehi : ℝ → ℝ := fun (x : ℝ) => if x > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x else if Real.log x > (10 : ℝ) then (2 : ℝ) / (√x * Real.log x) else if Real.log x > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x : ℝ), Real.exp (10 : ℝ) < x → ∑ x6 ∈ Finset.range ⌈x⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x) + M0 + Ehi x)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x4) + x1 + x3 x4) :=
  fun x hx => ⟨h₁ x hx, h₂ x hx⟩
