import Mathlib

-- child 1 zh: Axler (2018, INTEGERS 18, A52, 命题 7) 左半不等式在 x > e^100 上的特例: 素数倒数和 (p ≤ x) 不小于 log log x + B 减去 1/(20 log^3 x) + 3/(16 log^4 x)。
-- child 1 en: Axler (2018, INTEGERS 18, A52, Prop. 7), left inequality, specialised to x > e^100: the sum of 1/p over p <= x is at least log log x + B - (1/(20 log^3 x) + 3/(16 log^4 x)).
-- child 2 zh: 剩余段 e^100 < x 且 log x ≤ 132 上, 同一显式下界 log log x + B - 2964e-9/log x 成立。
-- child 2 en: Residual range e^100 < x with log x <= 132: the same explicit lower bound log log x + B - 2964e-9/log x holds.
-- Reason: Axler's error 1/(20 L^3) + 3/(16 L^4) is below 2964e-9/L once L = log x >= 132, so the
-- published bound (Theta error 0.15 x/log^3 x plus Abel summation) settles 132 < log x <= 3000;
-- only 100 < log x <= 132 still needs sharper zero-based Theta bounds. Integer x is handled by
-- applying child 1 at the integer ceil(x) - 1.

theorem Conjectures.Cuts.Cut09e169de91e1df7e6d12faa7
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x5 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (132 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  intro x hx hlog
  by_cases hcut : Real.log x ≤ 132
  · exact h₂ x hx hcut
  push Not at hcut
  have hx0 : 0 < x := lt_trans (Real.exp_pos 100) hx
  have hbig : (19035709164 : ℝ) ≤ x := by
    have he : Real.exp (Real.log x) = Real.exp (Real.log x / 12) ^ 12 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h1 : Real.log x / 12 + 1 ≤ Real.exp (Real.log x / 12) := Real.add_one_le_exp _
    have h2 : (12 : ℝ) ≤ Real.log x / 12 + 1 := by linarith
    have h3 : (12 : ℝ) ^ 12 ≤ Real.exp (Real.log x / 12) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (le_trans h2 h1) 12
    have h4 : (19035709164 : ℝ) ≤ (12 : ℝ) ^ 12 := by norm_num
    rw [Real.exp_log hx0] at he
    linarith
  have hn1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hx0))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = ⌈x⌉₊ := ⟨⌈x⌉₊ - 1, Nat.sub_add_cancel hn1⟩
  have hmcast : (m : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by exact_mod_cast hm
  have hxn : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hnx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  rw [← hm]
  have hyx : (m : ℝ) < x := by linarith
  have hxy : x - 1 ≤ (m : ℝ) := by linarith
  have hyA : (19035709163 : ℝ) ≤ (m : ℝ) := by linarith
  have hy0 : 0 < (m : ℝ) := by linarith
  have hE : Real.exp 100 + 1 < x := by
    have h1 : Real.exp 100 * Real.exp 32 = Real.exp 132 := by
      rw [← Real.exp_add]
      norm_num
    have h2 : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
    have h3 : Real.exp 132 < x := by
      rw [← Real.exp_log hx0]
      exact Real.exp_lt_exp.2 hcut
    have h4 : 1 ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
    nlinarith
  have hyE : Real.exp 100 < (m : ℝ) := by linarith
  have hA := h₁ (m : ℝ) hyE
  rw [Nat.floor_natCast] at hA
  have hdiff : Real.log x - Real.log (m : ℝ) ≤ 1 / 10 ^ 10 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at h1
    have h2 : x / (m : ℝ) - 1 ≤ 1 / 10 ^ 10 := by
      rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 (by norm_num)]
      nlinarith
    linarith
  have hℓ : (1319 / 10 : ℝ) ≤ Real.log (m : ℝ) := by
    have : (1 : ℝ) / 10 ^ 10 ≤ 1 / 10 := by norm_num
    linarith
  have hℓ0 : 0 < Real.log (m : ℝ) := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hll : Real.log (Real.log x) - Real.log (Real.log (m : ℝ)) ≤
      (1 / 10 ^ 10) / Real.log (m : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL0 hℓ0)
    rw [Real.log_div hL0.ne' hℓ0.ne'] at h1
    have h2 : Real.log x / Real.log (m : ℝ) - 1 =
        (Real.log x - Real.log (m : ℝ)) / Real.log (m : ℝ) := by
      field_simp
    rw [h2] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right hdiff hℓ0.le)
  have key : ∀ t : ℝ, (1319 / 10 : ℝ) ≤ t →
      (1 / 10 ^ 10) / t + ((1 : ℝ) / ((20 : ℝ) * t ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * t ^ (4 : ℕ)))
        ≤ 2964e-9 / (t + 1 / 10 ^ 10) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have e : (1 / 10 ^ 10) / t + ((1 : ℝ) / ((20 : ℝ) * t ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * t ^ (4 : ℕ)))
        = (80 * t ^ 3 / 10 ^ 10 + 4 * t + 15) / (80 * t ^ 4) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have p2 : (1319 / 10 : ℝ) * t ≤ t ^ 2 := by nlinarith
    have p3 : (1319 / 10 : ℝ) * t ^ 2 ≤ t ^ 3 := by nlinarith
    have p4 : (1319 / 10 : ℝ) * t ^ 3 ≤ t ^ 4 := by nlinarith
    norm_num
    nlinarith
  have hk := key (Real.log (m : ℝ)) hℓ
  have hLle : Real.log x ≤ Real.log (m : ℝ) + 1 / 10 ^ 10 := by linarith
  have hc : 2964e-9 / (Real.log (m : ℝ) + 1 / 10 ^ 10) ≤ 2964e-9 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hL0 hLle
  linarith
