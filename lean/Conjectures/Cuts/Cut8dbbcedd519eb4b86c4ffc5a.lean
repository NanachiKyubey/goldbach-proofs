import Mathlib

/-!
Cut of the mid-range Mertens upper bound: for exp 10 < x <= 10^12,
sum over primes p < x of 1/p is at most log log x + M0 + 2/(sqrt x log x).

The sum over p < ceil x equals the sum over p <= m with m = ceil x - 1, an integer
with m < x. So the real statement follows from
* child 1, a pure real-analysis fact: g(t) = log log t + 2/(sqrt t log t) is
  non-decreasing on [22026, infinity), since its derivative is
  (sqrt t log t - log t - 2) / (t^(3/2) (log t)^2) > 0 there;
* child 2, the bound at integer points 22026 <= m < 10^12, where the error
  term is evaluated at m itself.
Child 1 needs no number theory. Child 2 is the arithmetic content, now on a
discrete grid. A numerical scan up to 10^7 shows child 2 holds with slack at least
0.31/(sqrt m log m).
-/

-- child 1 zh: 函数 log log t + 2/(√t log t) 在 [22026, ∞) 上单调不减（纯实分析）。
-- child 1 en: The function log log t + 2/(√t log t) is non-decreasing on [22026, ∞) (pure real analysis).
-- child 2 zh: 对整数 22026 ≤ m < 10^12，素数 p ≤ m 的 1/p 之和不超过 log log m + M0 + 2/(√m log m)。
-- child 2 en: For integers 22026 ≤ m < 10^12, the sum of 1/p over primes p ≤ m is at most log log m + M0 + 2/(√m log m).

theorem Conjectures.Cuts.Cut8dbbcedd519eb4b86c4ffc5a
    (hMono : ∀ (s t : ℝ), (22026 : ℝ) ≤ s → s ≤ t → Real.log (Real.log s) + (2 : ℝ) / (√s * Real.log s) ≤ Real.log (Real.log t) + (2 : ℝ) / (√t * Real.log t))
    (hGrid : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (m : ℕ), (22026 : ℕ) ≤ m → m < (10 : ℕ) ^ (12 : ℕ) → ∑ p ∈ Finset.range (m + (1 : ℕ)) with Nat.Prime p, (1 : ℝ) / (↑p : ℝ) ≤ Real.log (Real.log (↑m : ℝ)) + x1 + (2 : ℝ) / (√(↑m : ℝ) * Real.log (↑m : ℝ))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  intro M0 x hx1 hx2
  have he : (22026 : ℝ) < Real.exp 10 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h4 : (22026 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
    linarith
  have hx0 : 0 ≤ x := by linarith
  set n := ⌈x⌉₊ with hn
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hn1 : 22027 ≤ n := by
    have : (22026 : ℝ) < (n : ℝ) := by linarith
    have : 22026 < n := by exact_mod_cast this
    omega
  have hn12 : n ≤ 10 ^ 12 := by
    have : (n : ℝ) ≤ ((10 ^ 12 : ℕ) : ℝ) := by
      rw [hn]
      exact_mod_cast (Nat.ceil_le.mpr (by push_cast; linarith))
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 22026 ≤ m := by omega
  have hm12 : m < 10 ^ 12 := by omega
  have hmx : (m : ℝ) ≤ x := by
    have : (n : ℝ) = (m : ℝ) + 1 := by rw [hm]; push_cast; ring
    linarith
  have hG := hGrid m hm1 hm12
  have hM := hMono (m : ℝ) x (by exact_mod_cast hm1) hmx
  rw [hm]
  linarith
