import Mathlib

-- Splitting the explicit Mertens lower bound on the finite band 10^15 .. 10^19 into the two
-- bands 10^15 .. 10^17 and 10^17 .. 10^19. The Mertens constant is an explicit real, so each
-- band is an independent closed sub-claim and the parent follows by one case split at 10^17.
-- Source: frozen statement of L-goldbach-cut-3a605e8f2acbb30061fb83c4, same range-halving
-- pattern as the merged Conjectures.Cuts.Cut2e58509b50a150764c644e8b.
-- child 1 zh: 有限带上半段 10^15 至 10^17 的 Mertens 倒数素数和显式下界。
-- child 1 en: Explicit Mertens reciprocal-prime lower bound on the band 10^15 to 10^17.
-- child 2 zh: 有限带上半段 10^17 至 10^19 的 Mertens 倒数素数和显式下界。
-- child 2 en: Explicit Mertens reciprocal-prime lower bound on the band 10^17 to 10^19.

theorem Conjectures.Cuts.Cutbefaf1663662b0a96869963c
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (17 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  intro x hx₁ hx₂
  by_cases h : x ≤ (10 : ℝ) ^ (17 : ℕ)
  · exact h₁ x hx₁ h
  · exact h₂ x (le_of_lt (not_le.mp h)) hx₂
