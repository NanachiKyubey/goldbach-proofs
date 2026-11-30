import Mathlib

/-!
Bridge for L-goldbach-cut-45d648a90cb7e15a0716df28.

The frozen statement bounds the reciprocal prime sum from below on 10^8 < x2 <= 10^12.  The bridge
splits that range into the lower half up to 10^10 and the upper half, and takes the two bounds by
cases on x2.
-/

-- child 1 zh: 下段 (10^8, 10^10] 上的同一下界。
-- child 1 en: The same lower bound on the lower range (10^8, 10^10].

-- child 2 zh: 上段 (10^10, 10^12] 上的同一下界。
-- child 2 en: The same lower bound on the upper range (10^10, 10^12].

theorem Conjectures.Cuts.Cut299f0f361b623d72ede0d47c
    (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 ∧ x2 ≤ (10 : ℝ) ^ (10 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))
    (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (10 : ℕ) < x2 ∧ x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  dsimp only
  intro x2 hlo hhi
  by_cases h : x2 ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact h₁ x2 ⟨hlo, h⟩
  · push_neg at h
    exact h₂ x2 ⟨h, hhi⟩
