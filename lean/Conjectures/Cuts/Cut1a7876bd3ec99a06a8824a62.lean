import Mathlib

-- child 1 zh: 在 x3 <= 5×10^18 的有限段上，该 Goldbach 型下界成立。
-- child 1 en: The Goldbach-type lower bound holds on the finite range x3 <= 5 * 10^18.
-- child 2 zh: 在 x3 >= 5×10^18 的尾段上，同一下界成立。
-- child 2 en: The same lower bound holds on the tail x3 >= 5 * 10^18.

theorem Conjectures.Cuts.Cut1a7876bd3ec99a06a8824a62
    (h₁ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) =>   ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x4 ∈ Finset.range x3 with x4.Coprime x3,       have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2);       (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x3 → x3 ≤ (5 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) x3, ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x3 - x9))
    (h₂ : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) =>   ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x4 ∈ Finset.range x3 with x4.Coprime x3,       have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2);       (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x3 → (5 : ℕ) * (10 : ℕ) ^ (18 : ℕ) ≤ x3 → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) x3, ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x3 - x9)) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) =>   ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x4 ∈ Finset.range x3 with x4.Coprime x3,       have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2);       (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x3 → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) x3, ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x3 - x9)) := by
  dsimp only
  intro x h1 h2 h3 h4 h5
  by_cases h : x ≤ (5 : ℕ) * (10 : ℕ) ^ (18 : ℕ)
  · exact h₁ x h1 h2 h3 h4 h5 h
  · exact h₂ x h1 h2 h3 h4 h5 (le_of_lt (lt_of_not_ge h))
