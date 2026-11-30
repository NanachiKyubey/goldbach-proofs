import Mathlib

-- child 1 zh: 对起点 X 充分大、长度 H 满足 √X ≤ H ≤ X 且 X ≤ 2H 的窗口，奇数写成素数加正指数二幂的表示总数至少为 1.3H。可用素数定理估计小二幂移位共用区间内的素数个数。
-- child 1 en: For every sufficiently large start X and window length H with X ≤ H², H ≤ X, and X ≤ 2H, odd targets have at least 1.3H total representations as a prime plus a power of two with positive exponent. Use the prime number theorem to count primes in an interval shared by the small shifts.
-- child 2 zh: 对起点 X 充分大、长度 H 满足 √X ≤ H ≤ X 且 2H < X 的窗口，奇数写成素数加正指数二幂的表示总数至少为 1.3H。可从移位后的素数计数之和入手，求一直适用到平方根长度的一致下界。
-- child 2 en: For every sufficiently large start X and window length H with X ≤ H², H ≤ X, and 2H < X, odd targets have at least 1.3H total representations as a prime plus a power of two with positive exponent. Seek a uniform lower bound on the sum of shifted prime counts down to square-root length.

-- The proportional-window route uses Chebyshev.tendsto_theta_div_atTop.
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html#Chebyshev.tendsto_theta_div_atTop
-- The endpoint errors from this theorem are o(X), so the same argument only
-- absorbs them uniformly when H is bounded below by a positive multiple of X.
theorem Conjectures.Cuts.Cut6d7045fbad260e0df6acbded
    (proportional : (
      have R : ℕ → ℕ := fun n =>
        {e ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) n) | Nat.Prime (n - (2 : ℕ) ^ e)}.card
      ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H ^ 2 → H ≤ X → X ≤ 2 * H →
        13 * H ≤ 10 * ∑ n ∈ Finset.Ico X (X + H) with Odd n, R n))
    (short : (
      have R : ℕ → ℕ := fun n =>
        {e ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) n) | Nat.Prime (n - (2 : ℕ) ^ e)}.card
      ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H ^ 2 → H ≤ X → 2 * H < X →
        13 * H ≤ 10 * ∑ n ∈ Finset.Ico X (X + H) with Odd n, R n)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → (13 : ℕ) * x4 ≤ (10 : ℕ) * ∑ x8 ∈ Finset.Ico x3 (x3 + x4) with Odd x8, x1 x8) := by
  obtain ⟨T₁, h₁⟩ := proportional
  obtain ⟨T₂, h₂⟩ := short
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hT hSquare hLength
  rcases le_or_gt X (2 * H) with hWindow | hWindow
  · exact h₁ X H ((le_max_left T₁ T₂).trans hT) hSquare hLength hWindow
  · exact h₂ X H ((le_max_right T₁ T₂).trans hT) hSquare hLength hWindow
