import Mathlib

-- child 1 zh: 给定任意布尔函数以及任意正的 e，若所有充分大的二进区间 [X, 2X] 上的真值计数至多为 C 乘 X 的 4/7+e 次幂，则所有前缀 [4, N] 上的计数至多为另一常数乘 (N+1) 的同次幂。
-- child 1 en: For every Boolean predicate and positive e, an eventual bound of C times X to the power 4/7+e for its count on [X, 2X] gives a bound of C1 times (N+1) to the same power for its count on every interval [4, N].
-- child 2 zh: 对每个正的 e，存在正常数 C 和阈值 N0，使得每个 X 至少为 N0 时，[X, 2X] 内大于等于 4 且不能写成两素数之和的偶数个数至多为 C 乘 X 的 4/7+e 次幂。
-- child 2 en: For every positive e there are a positive constant C and a threshold N0 such that, for all X at least N0, the count in [X, 2X] of even numbers at least four that are not sums of two primes is at most C times X to the power 4/7+e.

theorem Conjectures.Cuts.Cut6cc58f28a754d13f85f62232
    (hsum : ∀ (bad : ℕ → Bool) (e : ℝ), (0 : ℝ) < e →
      (∃ (C : ℝ) (N0 : ℕ), (0 : ℝ) < C ∧ ∀ (X : ℕ), N0 ≤ X →
        (↑((Finset.Icc X (2 * X)).filter (fun n => bad n = true)).card : ℝ) ≤ C * (↑X : ℝ) ^ ((4 / 7 : ℝ) + e)) →
      ∃ (C1 : ℝ), (0 : ℝ) < C1 ∧ ∀ (N : ℕ),
        (↑((Finset.Icc (4 : ℕ) N).filter (fun n => bad n = true)).card : ℝ) ≤ C1 * ((↑N : ℝ) + (1 : ℝ)) ^ ((4 / 7 : ℝ) + e))
    (hwindow : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N0 : ℕ), 0 < C ∧ ∀ X : ℕ, N0 ≤ X →
      (↑((Finset.Icc X (2 * X)).filter (fun n => 4 ≤ n ∧ Even n ∧
        ¬ ∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) ≤
          C * (X : ℝ) ^ ((4 / 7 : ℝ) + e)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), ↑{x5 ∈ Finset.Icc (4 : ℕ) x4 | (4 : ℕ) ≤ x5 ∧ Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6)}.card ≤ x3 * (↑x4 + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1)) := by
  intro e he
  let bad (n : ℕ) := decide (4 ≤ n ∧ Even n ∧
    ¬ ∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p))
  have hprefix := hsum bad e he (by
    simpa only [bad, decide_eq_true_eq] using hwindow e he)
  simpa only [bad, decide_eq_true_eq] using hprefix
