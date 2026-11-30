import Mathlib

-- child 1 zh: x2 落在中段区间 (10^8, 10^10] 时的倒数素数和上界。
-- child 1 en: Reciprocal prime sum bound on the lower mid-range (10^8, 10^10].
-- child 2 zh: x2 落在中段区间 (10^10, 10^12] 时的倒数素数和上界。
-- child 2 en: Reciprocal prime sum bound on the upper mid-range (10^10, 10^12].

theorem Conjectures.Cuts.Cut5a67958f1fbca37f52b37832
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (10 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (10 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  dsimp only at h₁ h₂ ⊢
  intro x2 hgt hle
  by_cases hc : x2 ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact h₁ x2 hgt hc
  · exact h₂ x2 (lt_of_not_ge hc) hle
