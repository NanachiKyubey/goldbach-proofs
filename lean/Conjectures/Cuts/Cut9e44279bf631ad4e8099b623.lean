import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Basic

-- child 1 zh: 小范围 2 ≤ x ≤ exp 10 上的 Mertens 倒数素数和双侧估计（可由 MertensSmallRangeCert 直接推出）。
-- child 1 en: Two-sided Mertens reciprocal-prime estimate on the small range 2 <= x <= exp 10, directly following from MertensSmallRangeCert.
-- child 2 zh: 大范围 exp 10 < x 上的分段误差 Mertens 倒数素数和双侧估计。
-- child 2 en: Two-sided piecewise-error Mertens reciprocal-prime estimate on the remaining range exp 10 < x.

theorem Conjectures.Cuts.Cut9e44279bf631ad4e8099b623
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), (2 : ℝ) ≤ x4 → x4 ≤ Real.exp 10 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ≤ Real.log (Real.log x4) + x1 + x3 x4)
    (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp 10 < x4 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ≤ Real.log (Real.log x4) + x1 + x3 x4)
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), (2 : ℝ) ≤ x4 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ≤ Real.log (Real.log x4) + x1 + x3 x4) := by
  dsimp only at h₁ h₂ ⊢
  intro x4 hx4
  by_cases hle : x4 ≤ Real.exp 10
  · exact h₁ x4 hx4 hle
  · exact h₂ x4 (lt_of_not_ge hle)
