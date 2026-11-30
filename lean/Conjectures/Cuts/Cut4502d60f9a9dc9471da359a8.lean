import Mathlib

-- child 1 zh: 网格低段 10^10 ≤ x5 ≤ 10^11 上的下界验证。
-- child 1 en: The lower-bound certificate on the lower grid range 10^10 <= x5 <= 10^11.
-- child 2 zh: 网格高段 10^11 < x5 ≤ 10^12 上的同一下界。
-- child 2 en: The same certificate on the upper grid range 10^11 < x5 <= 10^12.

theorem Conjectures.Cuts.Cut4502d60f9a9dc9471da359a8
    (h1 : have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4; have x2 : ℕ → ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3 → x3 ≤ (105 : ℕ) → x4 < x3 → x4.Coprime x3 → (10 : ℕ) ^ (10 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (11 : ℕ) → (10000 : ℕ) ∣ x5 → ↑(Min.min (x5 + (10000 : ℕ)) ((10 : ℕ) ^ (12 : ℕ))) / ↑x3.totient - x2 x5 ≤ x1 x3 x4 x5)
    (h2 : have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4; have x2 : ℕ → ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3 → x3 ≤ (105 : ℕ) → x4 < x3 → x4.Coprime x3 → (10 : ℕ) ^ (11 : ℕ) < x5 → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → (10000 : ℕ) ∣ x5 → ↑(Min.min (x5 + (10000 : ℕ)) ((10 : ℕ) ^ (12 : ℕ))) / ↑x3.totient - x2 x5 ≤ x1 x3 x4 x5) :
    (have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)) with x4 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x4; have x2 : ℕ → ℝ := fun (x2 : ℕ) => (4 : ℝ) * √↑x2 + Real.log ↑x2; ∀ (x3 x4 x5 : ℕ), (3 : ℕ) ≤ x3 → x3 ≤ (105 : ℕ) → x4 < x3 → x4.Coprime x3 → (10 : ℕ) ^ (10 : ℕ) ≤ x5 → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → (10000 : ℕ) ∣ x5 → ↑(Min.min (x5 + (10000 : ℕ)) ((10 : ℕ) ^ (12 : ℕ))) / ↑x3.totient - x2 x5 ≤ x1 x3 x4 x5) := by
  intro x1 x2 x3 x4 x5 h3 h105 hlt hcop h10 h12 hdvd
  by_cases hcut : x5 ≤ (10 : ℕ) ^ (11 : ℕ)
  · exact h1 x3 x4 x5 h3 h105 hlt hcop h10 hcut hdvd
  · exact h2 x3 x4 x5 h3 h105 hlt hcop (lt_of_not_ge hcut) h12 hdvd
