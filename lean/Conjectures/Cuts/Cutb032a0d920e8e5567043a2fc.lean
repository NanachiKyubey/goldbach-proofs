import Mathlib

-- child 1 zh: Axler 2018（Integers 18，A52，命题 7 右侧不等式）在 k ≥ 10^40 的整数处：素数倒数和不超过 log log k + B + 1/(20 log³k) + 3/(16 log⁴k)。
-- child 1 en: Axler 2018 (Integers 18, paper A52, Proposition 7, right-hand inequality, valid for x at least 46909074) at integers k from 10^40 on: the reciprocal prime sum up to k is at most log log k + B + 1/(20 log^3 k) + 3/(16 log^4 k).
-- child 2 zh: 剩余有限段：对 10^12 ≤ k < 10^40 的整数，证明 6.836e-6/log k 的上界。
-- child 2 en: Residual band: the 6.836e-6/log k upper bound for integers k with 10^12 at most k below 10^40.

theorem Conjectures.Cuts.Cutb032a0d920e8e5567043a2fc
    (hAxler : have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ k : ℕ, (10 : ℕ) ^ (40 : ℕ) ≤ k →
        ∑ p ∈ Finset.range (k + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log (k : ℝ)) + B + 1 / (20 * Real.log (k : ℝ) ^ 3) + 3 / (16 * Real.log (k : ℝ) ^ 4))
    (hBand : have B : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ));
      ∀ k : ℕ, (10 : ℕ) ^ (12 : ℕ) ≤ k → k < (10 : ℕ) ^ (40 : ℕ) →
        ∑ p ∈ Finset.range (k + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log (k : ℝ)) + B + 6836e-9 / Real.log (k : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑x2 : ℝ)) + x1 + 6836e-9 / Real.log (↑x2 : ℝ)) := by
  dsimp only at hAxler hBand ⊢
  intro k hk
  by_cases hsmall : k < (10 : ℕ) ^ (40 : ℕ)
  · exact hBand k hk hsmall
  · have hk40 : (10 : ℕ) ^ (40 : ℕ) ≤ k := Nat.le_of_not_lt hsmall
    have hA := hAxler k hk40
    -- the logarithm of k exceeds 90
    have hexp : Real.exp 90 < (10 : ℝ) ^ (40 : ℕ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h10 : Real.exp 10 < 22027 := by
        have h2 : Real.exp 10 = Real.exp 1 ^ (10 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc Real.exp 1 ^ (10 : ℕ) < (2.7182818286 : ℝ) ^ (10 : ℕ) :=
              pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          _ < 22027 := by norm_num
      have h3 : Real.exp 90 = Real.exp 10 ^ (9 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc Real.exp 10 ^ (9 : ℕ) < (22027 : ℝ) ^ (9 : ℕ) :=
            pow_lt_pow_left₀ h10 (Real.exp_pos 10).le (by norm_num)
        _ < (10 : ℝ) ^ (40 : ℕ) := by norm_num
    have hkR : (10 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk40
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hkR
    have hL : (90 : ℝ) ≤ Real.log (k : ℝ) := by
      have : Real.exp 90 < (k : ℝ) := lt_of_lt_of_le hexp hkR
      exact ((Real.lt_log_iff_exp_lt hkpos).2 this).le
    set L := Real.log (k : ℝ) with hLdef
    have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
    have key : 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) ≤ 6836e-9 / L := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hLpos]
      have hL2 : (8100 : ℝ) ≤ L ^ 2 := by nlinarith
      have hL4 : 0 < L ^ 4 := by positivity
      have hcore : 16 * L + 60 ≤ 6836e-9 * 320 * L ^ 3 := by nlinarith
      have : (1 * (16 * L ^ 4) + 20 * L ^ 3 * 3) * L = (16 * L + 60) * L ^ 4 := by ring
      rw [this]
      have : 6836e-9 * (20 * L ^ 3 * (16 * L ^ 4)) = (6836e-9 * 320 * L ^ 3) * L ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcore hL4.le
    linarith
