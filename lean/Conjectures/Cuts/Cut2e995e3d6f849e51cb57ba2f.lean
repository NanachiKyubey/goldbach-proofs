import Mathlib

/-!
Cut of the two-sided Mertens bound on 10^6 < x <= 10^12 by passing from the
real variable to the integer grid.

With n = ceil x, the sum over p < ceil x is the sum over p < n, and also the sum
over p <= m with m = n - 1 < x <= n. The lower main term log log t - 2964e-9/log t
and the upper main term log log t + 2/(sqrt t log t) are both non-decreasing on
[22026, infinity). So the real statement follows from the lower bound at n and the
upper bound at n - 1, on integers 10^6 < n <= 10^12.

Child 1 (lower monotonicity) is elementary. Child 2 (upper monotonicity) is the
already published task L-goldbach-cut-80bb1c47a4900ec8a2a88090. Child 3 is the
arithmetic content on the integer grid. This differs from the existing cut of
this task, which splits the range at 10^9.
-/

-- child 1 zh: 函数 log log t − 2964e-9/log t 在 [22026, ∞) 上单调不减（纯实分析）。
-- child 1 en: The function log log t − 2964e-9/log t is non-decreasing on [22026, ∞) (pure real analysis).
-- child 2 zh: 函数 log log t + 2/(√t log t) 在 [22026, ∞) 上单调不减（已发布的子任务）。
-- child 2 en: The function log log t + 2/(√t log t) is non-decreasing on [22026, ∞) (an already published task).
-- child 3 zh: 对整数 10^6 < n ≤ 10^12，素数 p < n 的 1/p 之和在 n 处满足下界，在 n − 1 处满足上界。
-- child 3 en: For integers 10^6 < n ≤ 10^12, the sum of 1/p over primes p < n satisfies the lower bound at n and the upper bound at n − 1.

theorem Conjectures.Cuts.Cut2e995e3d6f849e51cb57ba2f
    (hLow : ∀ (s t : ℝ), (22026 : ℝ) ≤ s → s ≤ t → Real.log (Real.log s) - 2964e-9 / Real.log s ≤ Real.log (Real.log t) - 2964e-9 / Real.log t)
    (hMono : ∀ (s t : ℝ), (22026 : ℝ) ≤ s → s ≤ t → Real.log (Real.log s) + (2 : ℝ) / (√s * Real.log s) ≤ Real.log (Real.log t) + (2 : ℝ) / (√t * Real.log t))
    (hGrid : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (n : ℕ), (10 : ℕ) ^ (6 : ℕ) < n → n ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log (↑n : ℝ)) + x1 - 2964e-9 / Real.log (↑n : ℝ) ≤ ∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (↑p : ℝ) ∧ ∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (↑p : ℝ) ≤ Real.log (Real.log (↑(n - 1) : ℝ)) + x1 + (2 : ℝ) / (√(↑(n - 1) : ℝ) * Real.log (↑(n - 1) : ℝ))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  intro M0 x hx1 hx2
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) < (10 : ℝ) ^ (6 : ℕ) := by positivity
    linarith
  set n := ⌈x⌉₊ with hn
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hn6 : (10 : ℕ) ^ (6 : ℕ) < n := by
    have : ((10 ^ 6 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hn12 : n ≤ (10 : ℕ) ^ (12 : ℕ) := by
    have : (n : ℝ) ≤ ((10 ^ 12 : ℕ) : ℝ) := by
      rw [hn]
      exact_mod_cast (Nat.ceil_le.mpr (by push_cast; linarith))
    exact_mod_cast this
  obtain ⟨hlo, hup⟩ := hGrid n hn6 hn12
  have hx22 : (22026 : ℝ) ≤ x := by
    have : (22026 : ℝ) ≤ (10 : ℝ) ^ (6 : ℕ) := by norm_num
    linarith
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    push_cast [Nat.cast_sub this]
    ring
  have hm22 : (22026 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 22026 ≤ n - 1 := by
      have : 10 ^ 6 < n := hn6
      omega
    exact_mod_cast this
  have hmx : ((n - 1 : ℕ) : ℝ) ≤ x := by rw [hm]; linarith
  have h1 := hLow x (n : ℝ) hx22 hxn
  have h2 := hMono ((n - 1 : ℕ) : ℝ) x hm22 hmx
  constructor
  · linarith
  · linarith
