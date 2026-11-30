import Mathlib

/-!
Cut of the two-sided Mertens bound on 10^9 < x <= 10^12 by passing from the
real variable to the integer grid, with the lower and upper grid bounds kept
as separate children.

With n = ceil x, the sum over p < ceil x is the sum over p < n and the sum over
p <= m with m = n - 1 < x <= n. Both main terms are non-decreasing on
[22026, infinity), which the published tasks L-goldbach-cut-983ce94d8e99a3773c774388
and L-goldbach-cut-80bb1c47a4900ec8a2a88090 state. So the real statement follows
from the lower bound at integers n with 10^9 < n <= 10^12 and the upper bound at
integers m with 10^9 <= m < 10^12. These grid forms are the ones a certificate over
consecutive primes checks directly.
-/

-- child 1 zh: log log t − 2964e-9/log t 在 [22026, ∞) 上单调不减（已发布并已证明）。
-- child 1 en: log log t − 2964e-9/log t is non-decreasing on [22026, ∞) (published and proved).
-- child 2 zh: log log t + 2/(√t log t) 在 [22026, ∞) 上单调不减（已发布并已证明）。
-- child 2 en: log log t + 2/(√t log t) is non-decreasing on [22026, ∞) (published and proved).
-- child 3 zh: 对整数 10^9 < n ≤ 10^12，素数 p < n 的 1/p 之和不小于 log log n + M0 − 2964e-9/log n。
-- child 3 en: For integers 10^9 < n ≤ 10^12, the sum of 1/p over primes p < n is at least log log n + M0 − 2964e-9/log n.
-- child 4 zh: 对整数 10^9 ≤ m < 10^12，素数 p ≤ m 的 1/p 之和不超过 log log m + M0 + 2/(√m log m)。
-- child 4 en: For integers 10^9 ≤ m < 10^12, the sum of 1/p over primes p ≤ m is at most log log m + M0 + 2/(√m log m).

theorem Conjectures.Cuts.Cut81119fc95089259e746a5d84
    (hLow : ∀ (s t : ℝ), (22026 : ℝ) ≤ s → s ≤ t → Real.log (Real.log s) - 2964e-9 / Real.log s ≤ Real.log (Real.log t) - 2964e-9 / Real.log t)
    (hMono : ∀ (s t : ℝ), (22026 : ℝ) ≤ s → s ≤ t → Real.log (Real.log s) + (2 : ℝ) / (√s * Real.log s) ≤ Real.log (Real.log t) + (2 : ℝ) / (√t * Real.log t))
    (hGridLow : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (n : ℕ), (10 : ℕ) ^ (9 : ℕ) < n → n ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log (↑n : ℝ)) + x1 - 2964e-9 / Real.log (↑n : ℝ) ≤ ∑ p ∈ Finset.range n with Nat.Prime p, (1 : ℝ) / (↑p : ℝ))
    (hGridUp : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (m : ℕ), (10 : ℕ) ^ (9 : ℕ) ≤ m → m < (10 : ℕ) ^ (12 : ℕ) → ∑ p ∈ Finset.range (m + (1 : ℕ)) with Nat.Prime p, (1 : ℝ) / (↑p : ℝ) ≤ Real.log (Real.log (↑m : ℝ)) + x1 + (2 : ℝ) / (√(↑m : ℝ) * Real.log (↑m : ℝ))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  intro M0 x hx1 hx2
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) < (10 : ℝ) ^ (9 : ℕ) := by positivity
    linarith
  set n := ⌈x⌉₊ with hn
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hn9 : (10 : ℕ) ^ (9 : ℕ) < n := by
    have : ((10 ^ 9 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hn12 : n ≤ (10 : ℕ) ^ (12 : ℕ) := by
    have : (n : ℝ) ≤ ((10 ^ 12 : ℕ) : ℝ) := by
      rw [hn]
      exact_mod_cast (Nat.ceil_le.mpr (by push_cast; linarith))
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm9 : (10 : ℕ) ^ (9 : ℕ) ≤ m := by omega
  have hm12 : m < (10 : ℕ) ^ (12 : ℕ) := by omega
  have hlo := hGridLow n hn9 hn12
  have hup := hGridUp m hm9 hm12
  have hx22 : (22026 : ℝ) ≤ x := by
    have : (22026 : ℝ) ≤ (10 : ℝ) ^ (9 : ℕ) := by norm_num
    linarith
  have hmx : (m : ℝ) ≤ x := by
    have : (n : ℝ) = (m : ℝ) + 1 := by rw [hm]; push_cast; ring
    linarith
  have hm22 : (22026 : ℝ) ≤ (m : ℝ) := by
    have : (22026 : ℕ) ≤ m := by
      have : (10 : ℕ) ^ (9 : ℕ) = 1000000000 := by norm_num
      omega
    exact_mod_cast this
  have h1 := hLow x (n : ℝ) hx22 hxn
  have h2 := hMono (m : ℝ) x hm22 hmx
  constructor
  · linarith
  · rw [hm]
    linarith
