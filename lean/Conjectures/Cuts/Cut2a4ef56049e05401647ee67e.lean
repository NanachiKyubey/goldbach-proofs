import Mathlib

-- child 1 zh: 倒数素数和的下界在 (10^12, 10^15] 的有限整数段上成立。
-- child 1 en: The reciprocal-prime-sum lower bound holds on the finite integer range (10^12, 10^15].
-- child 2 zh: 同一倒数素数和下界在整数 x2 > 10^15 的无穷尾段上成立。
-- child 2 en: The same lower bound holds on the infinite tail of integers x2 > 10^15.
theorem Conjectures.Cuts.Cut2a4ef56049e05401647ee67e
    (h1 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ));
      ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (15 : ℕ) → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ))
    (h2 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ));
      ∀ (x2 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ));
      ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → Real.log (Real.log (↑x2 : ℝ)) + x1 - 2964e-9 / Real.log (↑x2 : ℝ) ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  dsimp only at h1 h2 ⊢
  intro x2 hx
  by_cases h : x2 ≤ (10 : ℕ) ^ (15 : ℕ)
  · exact h1 x2 hx h
  · exact h2 x2 (lt_of_not_ge h)
