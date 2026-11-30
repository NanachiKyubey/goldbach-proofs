import Mathlib

-- child 1 en: Certify the unrestricted Chebyshev error on the finite window using the published Buthe constant 0.94.
-- child 1 zh: 在指定有限窗口核验不分剩余类的切比雪夫函数误差，采用布特的系数零点九四。
-- child 2 en: Bound the discrepancy of each reduced residue class from the total Chebyshev mass divided by the totient, reserving only its modulus-dependent share of the global error.
-- child 2 zh: 以实际切比雪夫总量除以欧拉函数为中心，控制每个既约剩余类的偏差，按模数为全局误差留出份额。

theorem Conjectures.Cuts.Cutbb98d32e76b021f10ee45375
    (h₁ : ∀ n : ℕ, 8000000000 ≤ n → n ≤ 10 ^ 12 →
      |(∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ)| ≤ ((94 / 100 : ℝ) * Real.sqrt (n : ℝ)))
    (h₂ : ∀ q a n : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      8000000000 ≤ n → n ≤ 10 ^ 12 →
      |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) - (∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) / (q.totient : ℝ)| ≤
        (4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ)) - ((94 / 100 : ℝ) * Real.sqrt (n : ℝ)) / (q.totient : ℝ)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a n hq hQ ha hc hN hn
  let T : ℝ := (∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k)
  let S : ℝ := (∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k)
  let P : ℝ := (q.totient : ℝ)
  let R : ℝ := ((94 / 100 : ℝ) * Real.sqrt (n : ℝ))
  let B : ℝ := (4 * Real.sqrt (n : ℝ) + Real.log (n : ℝ))
  have htotal : |T - (n : ℝ)| ≤ R := h₁ n hN hn
  have hclass : |S - T / P| ≤ B - R / P := h₂ q a n hq hQ ha hc hN hn
  have hP : 0 ≤ P := Nat.cast_nonneg q.totient
  have hscaled : |(T - (n : ℝ)) / P| ≤ R / P := by
    rw [abs_div, abs_of_nonneg hP]
    exact div_le_div_of_nonneg_right htotal hP
  change |S - (n : ℝ) / P| ≤ B
  calc
    |S - (n : ℝ) / P| = |(S - T / P) + (T - (n : ℝ)) / P| := by
      rw [sub_div]
      congr 1
      ring
    _ ≤ |S - T / P| + |(T - (n : ℝ)) / P| := abs_add_le _ _
    _ ≤ B := by linarith only [hclass, hscaled]
