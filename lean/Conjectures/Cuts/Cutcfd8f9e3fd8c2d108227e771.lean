import Mathlib

-- child 1 zh: 小模数段：对 3 ≤ q ≤ 30 的互素剩余类，AP 上的 ψ 误差绝对值不超过 x/(10080·log x)。
-- child 1 en: The small-modulus range: for 3 ≤ q ≤ 30 and coprime residues, the absolute psi error on the progression stays within x/(10080·log x).
-- child 2 zh: 较大模数段：对 31 ≤ q ≤ 105 的互素剩余类，AP 上的 ψ 误差绝对值不超过 x/(10080·log x)。
-- child 2 en: The large-modulus range: for 31 ≤ q ≤ 105 and coprime residues, the absolute psi error on the progression stays within x/(10080·log x).
theorem Conjectures.Cuts.Cutcfd8f9e3fd8c2d108227e771
    (small :
      ∀ (q a x : ℕ), (3 : ℕ) ≤ q → q ≤ (30 : ℕ) → a < q → Nat.Coprime a q → (10 : ℕ) ^ (12 : ℕ) ≤ x →
        |∑ x9 ∈ Finset.range (x + (1 : ℕ)) with x9 % q = a % q, ArithmeticFunction.vonMangoldt x9 -
            (∑ x9 ∈ Finset.range (x + (1 : ℕ)) with x9.Coprime q, ArithmeticFunction.vonMangoldt x9) / ↑q.totient|
          ≤ ↑x / ((10080 : ℝ) * Real.log ↑x))
    (large :
      ∀ (q a x : ℕ), (31 : ℕ) ≤ q → q ≤ (105 : ℕ) → a < q → Nat.Coprime a q → (10 : ℕ) ^ (12 : ℕ) ≤ x →
        |∑ x9 ∈ Finset.range (x + (1 : ℕ)) with x9 % q = a % q, ArithmeticFunction.vonMangoldt x9 -
            (∑ x9 ∈ Finset.range (x + (1 : ℕ)) with x9.Coprime q, ArithmeticFunction.vonMangoldt x9) / ↑q.totient|
          ≤ ↑x / ((10080 : ℝ) * Real.log ↑x)) :
    (∀ (q a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → a < q → Nat.Coprime a q → (10 : ℕ) ^ (12 : ℕ) ≤ x →
      |∑ x9 ∈ Finset.range (x + (1 : ℕ)) with x9 % q = a % q, ArithmeticFunction.vonMangoldt x9 -
          (∑ x9 ∈ Finset.range (x + (1 : ℕ)) with x9.Coprime q, ArithmeticFunction.vonMangoldt x9) / ↑q.totient|
        ≤ ↑x / ((10080 : ℝ) * Real.log ↑x)) := by
  intro q a x hq3 hq105 ha hcop hx
  by_cases hsmall : q ≤ (30 : ℕ)
  · exact small q a x hq3 hsmall ha hcop hx
  · have hq31 : (31 : ℕ) ≤ q := by omega
    exact large q a x hq31 hq105 ha hcop hx
