import Mathlib

-- child 1 zh: 对数尺度前半段 (3000 ≤ log x ≤ 4500) 上，Mertens 倒数和下界成立。
-- child 1 en: The Mertens lower bound holds on 3000 <= log x <= 4500.
-- child 2 zh: 对数尺度后半段 (log x ≥ 4500) 上，同一显式下界成立。
-- child 2 en: The same explicit bound holds on log x >= 4500.
theorem Conjectures.Cuts.Cut5b5d76f28e04cf84ed9a5e04
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (3000 : ℝ) ≤ Real.log x2 → Real.log x2 ≤ (4500 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (4500 : ℝ) ≤ Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (3000 : ℝ) ≤ Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  intro x hx hlog
  by_cases hcut : Real.log x ≤ 4500
  · exact h₁ x hx hlog hcut
  · exact h₂ x hx (le_of_lt (lt_of_not_ge hcut))
