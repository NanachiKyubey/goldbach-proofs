import Mathlib

-- child 1 zh: 对数下半段 log x ≤ 150 的素数倒数和上界。
-- child 2 zh: 对数上半段 150 ≤ log x ≤ 200 的同一上界。

theorem Conjectures.Cuts.Cut4e304d17fc95c5f0325806c7
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → x1 ≤ Real.exp (200 : ℝ) → Real.log x1 ≤ (150 : ℝ) → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → x1 ≤ Real.exp (200 : ℝ) → (150 : ℝ) ≤ Real.log x1 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → x1 ≤ Real.exp (200 : ℝ) → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1) := by
  intro x1 h0 h1 h2
  by_cases h : Real.log x1 ≤ (150 : ℝ)
  · exact h₁ x1 h0 h1 h2 h
  · have hge : (150 : ℝ) ≤ Real.log x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h0 h1 h2 hge
