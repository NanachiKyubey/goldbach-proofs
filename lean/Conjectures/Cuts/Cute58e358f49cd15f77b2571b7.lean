import Mathlib

-- child 1 zh: 下段 x1 不超过十的二十一次方。
-- child 1 en: Lower segment up to ten to the twenty-first.
-- child 2 zh: 上段 x1 超过十的二十一次方。
-- child 2 en: Upper segment above ten to the twenty-first.

theorem Conjectures.Cuts.Cute58e358f49cd15f77b2571b7
    (hA : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (21 : ℕ) → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1)
    (hB : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → (10 : ℝ) ^ (21 : ℕ) < x1 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1) := by
  intro x1 h1 h2 h3
  by_cases h : x1 ≤ (10 : ℝ) ^ (21 : ℕ)
  · exact hA x1 h1 h2 h3 h
  · exact hB x1 h1 h2 h3 (not_le.mp h)
