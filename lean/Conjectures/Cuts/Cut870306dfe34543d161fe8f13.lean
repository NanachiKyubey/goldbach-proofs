import Mathlib

-- child 1 zh: 下段 x3 不超过五乘十的十八次方时成立。
-- child 1 en: Lower segment up to five times ten to the eighteenth.
-- child 2 zh: 上段 x3 超过五乘十的十八次方时成立。
-- child 2 en: Upper segment above five times ten to the eighteenth.

theorem Conjectures.Cuts.Cut870306dfe34543d161fe8f13
    (h1 : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x4 ∈ Finset.range x3 with x4.Coprime x3, have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2); (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x3 → x3 ≤ (5000000000000000000 : ℕ) → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) x3, ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x3 - x9))
    (h2 : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x4 ∈ Finset.range x3 with x4.Coprime x3, have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2); (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x3 → (5000000000000000000 : ℕ) < x3 → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) x3, ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x3 - x9)) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x4 ∈ Finset.range x3 with x4.Coprime x3, have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2); (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x3 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x3 → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) x3, ArithmeticFunction.vonMangoldt x9 * ArithmeticFunction.vonMangoldt (x3 - x9)) := by
  intro f w x3 ha hb hc hd he
  by_cases h : x3 ≤ (5000000000000000000 : ℕ)
  · exact h1 x3 ha hb hc hd he h
  · exact h2 x3 ha hb hc hd he (by omega)
