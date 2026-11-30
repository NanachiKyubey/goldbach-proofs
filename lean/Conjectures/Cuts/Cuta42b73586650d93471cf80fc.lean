import Mathlib

-- Halving the logarithmic infinite tail exp(100) < x2 at exp(200). The Mertens-type constant is a
-- local definition in the frozen statement, so both halves are zeta-reduced before the split and
-- every constant on the right-hand side is kept verbatim.
-- Source: frozen statement of L-goldbach-cut-871698088c7b9a82f402a542.
-- child 1 zh: exp(100) < x2 <= exp(200) 段上的倒数素数和显式上界。
-- child 1 en: Explicit reciprocal-prime upper bound on exp(100) < x2 <= exp(200).
-- child 2 zh: x2 >= exp(200) 段上的倒数素数和显式上界。
-- child 2 en: Explicit reciprocal-prime upper bound on the tail x2 >= exp(200).

theorem Conjectures.Cuts.Cuta42b73586650d93471cf80fc
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → x2 ≤ Real.exp (200 : ℝ) → (3000 : ℝ) ≤ Real.log x2 → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (200 : ℝ) ≤ x2 → (3000 : ℝ) ≤ Real.log x2 → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (3000 : ℝ) ≤ Real.log x2 → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only at h₁ h₂ ⊢
  intro x2 a0 a1
  by_cases h : x2 ≤ Real.exp (200 : ℝ)
  · exact h₁ x2 a0 h a1
  · exact h₂ x2 (le_of_lt (not_le.mp h)) a1
