import Mathlib

-- Splitting the explicit Mertens reciprocal-prime upper bound on the finite band 10^15 .. 10^19
-- into the bands 10^15 .. 10^17 and 10^17 .. 10^19. The Mertens constant is an explicit real,
-- so each band is an independent closed sub-claim and the parent follows by one case split at 10^17.
-- Source: frozen statement of L-goldbach-cut-3b4d32ab2f171509cb772dd5.
-- child 1 zh: 有限带下半段 10^15 至 10^17 的 Mertens 倒数素数和显式上界。
-- child 1 en: Explicit Mertens reciprocal-prime upper bound on the band 10^15 to 10^17.
-- child 2 zh: 有限带上半段 10^17 至 10^19 的 Mertens 倒数素数和显式上界。
-- child 2 en: Explicit Mertens reciprocal-prime upper bound on the band 10^17 to 10^19.

theorem Conjectures.Cuts.Cutfd47d8af31976f5984ee636c
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (17 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only at h₁ h₂ ⊢
  intro x hx₁ hx₂
  by_cases h : x ≤ (10 : ℝ) ^ (17 : ℕ)
  · exact h₁ x hx₁ h
  · exact h₂ x (le_of_lt (not_le.mp h)) hx₂
