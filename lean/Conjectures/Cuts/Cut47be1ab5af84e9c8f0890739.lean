import Mathlib

-- Range split of the frozen window 8·10^9 ≤ n ≤ 10^10 at n = 9·10^9.
-- child 1 zh: 低段 8·10^9 ≤ n ≤ 9·10^9 上，模数 3 ≤ q ≤ 105 的等差数列 ψ 误差不超过 4√n + log n。
-- child 1 en: On the low segment 8·10^9 ≤ n ≤ 9·10^9, the progression psi error for moduli 3 ≤ q ≤ 105 is at most 4 sqrt(n) + log n.
-- child 2 zh: 高段 9·10^9 ≤ n ≤ 10^10 上的同一误差界。
-- child 2 en: The same error bound on the high segment 9·10^9 ≤ n ≤ 10^10.
--
-- Motivation: the finite certificate work for this window scales with the
-- interval length, so splitting the range lets the two segments be produced
-- and kernel-checked independently and in parallel. This differs from the two
-- existing cuts of this task (run 1795858386130031 splits by parity of the
-- modulus; run 1795865356377085 splits into one-sided grid-node bounds):
-- here each premise keeps the full two-sided bound and the full modulus
-- range, but restricts n to a closed subinterval. The premises are independent
-- closed propositions, and the parent follows by a case split on n ≤ 9·10^9.

theorem Conjectures.Cuts.Cut47be1ab5af84e9c8f0890739
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (9000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a n hq3 hq105 ha hcop hn8 hn10
  by_cases h : n ≤ (9000000000 : ℕ)
  · exact h₁ q a n hq3 hq105 ha hcop hn8 h
  · exact h₂ q a n hq3 hq105 ha hcop (not_le.mp h).le hn10
