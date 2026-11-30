import Mathlib

-- child 1 zh: exp 10 < x ≤ 10^12 段的分段 Mertens 双侧估计。
-- child 2 zh: x ≥ 10^12 段（e2 换 6836e-9 支）的同一双侧估计。

theorem Conjectures.Cuts.Cut02028121179fa30b968eaa06
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → x4 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x4) + x1 + x3 x4)
    (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → (10 : ℝ) ^ (12 : ℕ) ≤ x4 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x4) + x1 + x3 x4) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x4) + x1 + x3 x4) := by
  intro x1 x2 x3 x4 h4
  by_cases h : x4 ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h₁ x4 h4 h
  · have hge : (10 : ℝ) ^ (12 : ℕ) ≤ x4 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x4 h4 hge
