import Mathlib

-- child 1 zh: 3000 ≤ log x ≤ 4500 的 Mertens 倒数和显式上界。
-- child 2 zh: log x ≥ 4500 尾段的同一显式上界。

theorem Conjectures.Cuts.Cut08ee6a8c6b68d088881e3fdd
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (3000 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (4500 : ℝ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)
    (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (3000 : ℝ) ≤ Real.log x2 → (4500 : ℝ) ≤ Real.log x2 → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (3000 : ℝ) ≤ Real.log x2 → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  intro x1 x2 h1 h2
  by_cases h : Real.log x2 ≤ (4500 : ℝ)
  · exact h₁ x2 h1 h2 h
  · have hge : (4500 : ℝ) ≤ Real.log x2 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x2 h1 h2 hge
