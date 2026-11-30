import Mathlib

-- child 1 zh: 下段 x1 不超过十的四十次方。
-- child 1 en: Lower segment up to ten to the fortieth.
-- child 2 zh: 上段 x1 超过十的四十次方。
-- child 2 en: Upper segment above ten to the fortieth.

theorem Conjectures.Cuts.Cutc75f50dbde106b9f31a1944a
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (30 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (40 : ℕ) → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x3) + (1 : ℝ) / ↑↑x3)) + 6836e-9 / Real.log x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (30 : ℕ) < x1 → (10 : ℝ) ^ (40 : ℕ) < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x3) + (1 : ℝ) / ↑↑x3)) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (30 : ℕ) < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x3) + (1 : ℝ) / ↑↑x3)) + 6836e-9 / Real.log x1) := by
  intro x1 h1
  by_cases h : x1 ≤ (10 : ℝ) ^ (40 : ℕ)
  · exact hA x1 h1 h
  · exact hB x1 h1 (not_le.mp h)
