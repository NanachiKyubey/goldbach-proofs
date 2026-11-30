import Mathlib

-- child 1 zh: 大 x 分支 x3 大于 10 的 13 次方，对所有奇合数模统一成立。
-- child 1 en: Large x branch above 10 to the 13th power, for every odd composite modulus.
-- child 2 zh: 模大于 100 的分支，此时 3 到 105 之间只剩 105 这个奇合数模。
-- child 2 en: Modulus above 100 branch, where 105 is the only odd composite modulus up to 105.

theorem Conjectures.Cuts.Cut7494ac699ba5e87cafc5cfcb
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (10 : ℕ) ^ (13 : ℕ) < x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (100 : ℕ) < x1 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 ha hb hc hd he hf hg hdisj
  rcases hdisj with h | h
  · exact h1 x1 x2 x3 ha hb hc hd he hf hg h
  · exact h2 x1 x2 x3 ha hb hc hd he hf hg h
