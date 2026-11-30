import Mathlib

-- child 1 zh: 在尾段起点到 10^19 之间（Büthe 表的右端），包含端点素数的同一上界成立，属于有限区间核验。
-- child 1 en: The same prime-endpoint upper bound holds on the finite range 10^12 <= k <= 10^19.
-- child 2 zh: 在 10^19 之后的解析尾段，同样的端点素数上界成立。
-- child 2 en: The same prime-endpoint upper bound holds on the analytic tail k >= 10^19.

theorem Conjectures.Cuts.Cute861f18e46d72927ee54baa3
    (h₁ : ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (19 : ℕ) →
      ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤
        Real.log (Real.log (↑x2 : ℝ)) + (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ))) + 6836e-9 / Real.log (↑x2 : ℝ))
    (h₂ : ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) ≤ x2 →
      ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤
        Real.log (Real.log (↑x2 : ℝ)) + (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ))) + 6836e-9 / Real.log (↑x2 : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑x2 : ℝ)) + x1 + 6836e-9 / Real.log (↑x2 : ℝ)) := by
  intro x1 x2 hx
  by_cases h : x2 ≤ (10 : ℕ) ^ (19 : ℕ)
  · exact h₁ x2 hx h
  · exact h₂ x2 (by omega)
