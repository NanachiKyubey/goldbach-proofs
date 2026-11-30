import Mathlib

-- child 1 zh: Bennett–Martin–O'Bryant–Rechnitzer（2018，Illinois J. Math. 62，427–532）定理 1.9 的 ψ 部分（无条件，数值验证）：对 5 < q ≤ 100 且 q 不同余于 2 模 4，有 x₂(q) = 10^13，于是 1 ≤ y ≤ x ≤ 10^13 时 |ψ(y;q,a) − y/φ(q)| ≤ 1.745√x；这里取整数 y = x 和奇模数 5 < q ≤ 100、0 ≤ a < q。
-- child 1 en: Bennett, Martin, O'Bryant and Rechnitzer (2018, Illinois J. Math. 62, 427-532), Theorem 1.9, psi part (unconditional, computational): for 5 < q <= 100 with q not 2 mod 4 one has x_2(q) = 10^13, so |psi(y;q,a) - y/phi(q)| <= 1.745 sqrt(x) for 1 <= y <= x <= 10^13; used here at integer y = x, odd 5 < q <= 100 and 0 <= a < q.
-- child 2 zh: 剩余部分：奇合数模 3 ≤ q ≤ 105 上的同一 x/(3360 log x) 双侧界，只需对 x > 10^13 或 q > 100（即 q = 105）证明。
-- child 2 en: Residual: the same two-sided x/(3360 log x) bound for odd composite moduli 3 <= q <= 105, needed only when x > 10^13 or q > 100 (that is, q = 105).
-- Transfer: an odd composite q >= 3 is at least 9; on 10^12 <= x <= 10^13 one has sqrt x >= 10^6 and log x <= 44 log 2 < 30.5, so 1.745 sqrt x * 3360 log x <= x.

theorem Conjectures.Cuts.Cutfd3af527de09cf148c3333e6
    (hBMOR : ∀ (q a x : ℕ), (5 : ℕ) < q → q ≤ (100 : ℕ) → Odd q → a < q → a.Coprime q →
      (1 : ℕ) ≤ x → x ≤ (10 : ℕ) ^ (13 : ℕ) →
      |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q, ArithmeticFunction.vonMangoldt n -
          ↑x / ↑q.totient| ≤ (1.745 : ℝ) * √↑x)
    (hRest : ∀ (q a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → Odd q → ¬Nat.Prime q → a < q → a.Coprime q →
      (10 : ℕ) ^ (12 : ℕ) ≤ x → ((10 : ℕ) ^ (13 : ℕ) < x ∨ (100 : ℕ) < q) →
      |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q, ArithmeticFunction.vonMangoldt n -
          ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro q a x hq3 hq105 hodd hnp ha hcop hx12
  by_cases hc : (10 : ℕ) ^ (13 : ℕ) < x ∨ (100 : ℕ) < q
  · exact hRest q a x hq3 hq105 hodd hnp ha hcop hx12 hc
  · push Not at hc
    obtain ⟨hx13, hq100⟩ := hc
    have hq5 : (5 : ℕ) < q := by
      by_contra hle
      push Not at hle
      interval_cases q
      · exact hnp (by norm_num)
      · exact absurd hodd (by decide)
      · exact hnp (by norm_num)
    have hB := hBMOR q a x hq5 hq100 hodd ha hcop (le_trans (Nat.one_le_pow _ _ (by norm_num)) hx12) hx13
    have hxR12 : (10 : ℝ) ^ (12 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx12
    have hxR13 : (x : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) := by exact_mod_cast hx13
    have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (by positivity) hxR12
    -- log x is positive and below 30.5
    have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ (12 : ℕ) by norm_num])
    have hlogub : Real.log (x : ℝ) < 30.5 := by
      have h1 : Real.log (x : ℝ) ≤ Real.log ((2 : ℝ) ^ (44 : ℕ)) :=
        Real.log_le_log hx0 (le_trans hxR13 (by norm_num))
      rw [Real.log_pow] at h1
      have h2 := Real.log_two_lt_d9
      push_cast at h1
      linarith
    -- sqrt x is at least 10^6
    have hsq : (1000000 : ℝ) ≤ √(x : ℝ) := by
      rw [show (1000000 : ℝ) = √((1000000 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsqx : √(x : ℝ) * √(x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx0.le
    have hden : 0 < (3360 : ℝ) * Real.log (x : ℝ) := by positivity
    have key : (1.745 : ℝ) * √(x : ℝ) ≤ (x : ℝ) / ((3360 : ℝ) * Real.log (x : ℝ)) := by
      rw [le_div_iff₀ hden]
      have hs0 : 0 ≤ √(x : ℝ) := Real.sqrt_nonneg _
      have : (1.745 : ℝ) * √(x : ℝ) * ((3360 : ℝ) * Real.log (x : ℝ)) ≤
          (1.745 : ℝ) * √(x : ℝ) * ((3360 : ℝ) * 30.5) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    exact le_trans hB key
