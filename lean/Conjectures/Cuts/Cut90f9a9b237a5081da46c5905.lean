import Mathlib

-- Cut for L-goldbach-cut-d7d0f5c543d7a4b7315b7ae8 (route parent: L-goldbach-chen-short-target-window).
-- References:
-- - Grimmelt-Teravainen (Aug 2025), https://arxiv.org/html/2508.16400v1 (Sections 3, 5, 6, 7, 8).
-- - Discussion 6249 by rruixi: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6249
--   (confirmed sibling short-window double-Chen cuts cannot close from existing corpus modules; 0 exceptions up to 2e6).
-- - Discussion 5488 by ranxu10: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5488
--   (static guard rejects tight modulo form, so all three children use Nat.mod n 6 = 4).
-- Bottleneck and substantive difference from existing cuts:
-- Unlike prior depth 1-3 interval bisections and the H-scale L2 deficit cut (Cut7a5d2822f365e36fbcea0339),
-- this cut factors the double-Chen count through z = floor(X^(1/32)) rough quadruples Q(n) and
-- prime pairs with z-rough shifts P(n): Child 1 isolates an unconditionally provable 4D beta-sieve lower
-- bound for Q(n), Child 2 isolates the short-window prime-to-Cramer rough-model L2 transfer (without P2),
-- and Child 3 isolates the short-window Chen-sieve P2 upgrade from P(n) to R(n).
-- Combination: on every exception (R(n) = 0), h1 yields c0*c1*c2*T <= c2*max(0, c1*Q(n)-P(n)) + max(0, c2*P(n)-R(n));
-- squaring via (a+b)^2 <= 2a^2 + 2b^2 and summing over S(X, H) using h2 and h3 gives
-- E.card <= C * H^(1 - min(d1, d2)) <= (1/8) * H^(1 - min(d1, d2)/2) for all sufficiently large X.
-- child 1 zh: 确定性四维粗数筛下界：对所有充分大 X 及 [X, 2X] 内模 6 余 4 的 n，满足 m, m+2, n-m, n-m+2 均为 X^(1/32)-粗数的计数至少为 c0 * X / (log X)^4。
-- child 1 en: Deterministic 4-dimensional rough-number sieve lower bound: for all large X and all n in [X, 2X] with n = 4 mod 6, the number of m <= n with m, m+2, n-m, n-m+2 all X^(1/32)-rough is at least c0 * X / (log X)^4.
-- child 2 zh: 短窗素数到 Cramer 粗数模型的 L2 传递：在 [X+3H/4+1, X+7H/8] 模 6 余 4 目标上，双素数配 X^(1/32)-粗平移的表示数相对 c1 倍四维粗数模型的 L2 亏格受 H^(1-d1) * (X/(log X)^4)^2 控制。
-- child 2 en: Short-window prime-to-Cramer rough-model L2 transfer: on n = 4 mod 6 in [X+3H/4+1, X+7H/8], the L2 deficit of prime pairs with X^(1/32)-rough shifts below c1 times the 4-rough model is at most H^(1-d1) * (X/(log X)^4)^2.
-- child 3 zh: 短窗陈氏筛主筛升级：在 [X+3H/4+1, X+7H/8] 模 6 余 4 目标上，双陈素数表示数相对 c2 倍双素数配 X^(1/32)-粗平移计数的 L2 亏格受 H^(1-d2) * (X/(log X)^4)^2 控制。
-- child 3 en: Short-window Chen-sieve P2 upgrade: on n = 4 mod 6 in [X+3H/4+1, X+7H/8], the L2 deficit of double-Chen representations below c2 times the prime-pair X^(1/32)-rough-shift count is at most H^(1-d2) * (X/(log X)^4)^2.

theorem Conjectures.Cuts.Cut90f9a9b237a5081da46c5905
  (h₁ : ∃ (c0 : ℝ), (0 : ℝ) < c0 ∧ ∃ (X1 : ℕ), ∀ (X : ℕ), X1 ≤ X →
    let z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt X))))
    ∀ (n : ℕ), X ≤ n → n ≤ (2 : ℕ) * X → Nat.mod n (6 : ℕ) = (4 : ℕ) →
      c0 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (4 : ℕ)) ≤
        (((Finset.range (n + (1 : ℕ))).filter (fun m =>
          z < m.minFac ∧ z < (m + (2 : ℕ)).minFac ∧
          z < (n - m).minFac ∧ z < (n - m + (2 : ℕ)).minFac)).card : ℝ))
  (h₂ : ∃ (c1 : ℝ), (0 : ℝ) < c1 ∧ ∃ (d1 : ℝ), (0 : ℝ) < d1 ∧ d1 < (1 : ℝ) ∧
    ∃ (X2 : ℕ), ∀ (X : ℕ), X2 ≤ X →
      let z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt X))))
      ∀ (H : ℕ), X ≤ H ^ (2 : ℕ) → H ≤ X →
        @Finset.sum ℕ ℝ _ ((Finset.Icc (X + (3 : ℕ) * H / (4 : ℕ) + (1 : ℕ)) (X + (7 : ℕ) * H / (8 : ℕ))).filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ)))
          (fun n => (max (0 : ℝ) (c1 *
            (((Finset.range (n + (1 : ℕ))).filter (fun m =>
              z < m.minFac ∧ z < (m + (2 : ℕ)).minFac ∧
              z < (n - m).minFac ∧ z < (n - m + (2 : ℕ)).minFac)).card : ℝ) -
            (((Finset.range (n + (1 : ℕ))).filter (fun p =>
              Nat.Prime p ∧ z < (p + (2 : ℕ)).minFac ∧
              Nat.Prime (n - p) ∧ z < (n - p + (2 : ℕ)).minFac)).card : ℝ))) ^ (2 : ℕ))
        ≤ (H : ℝ) ^ ((1 : ℝ) - d1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (4 : ℕ)) ^ (2 : ℕ))
  (h₃ : ∃ (c2 : ℝ), (0 : ℝ) < c2 ∧ ∃ (d2 : ℝ), (0 : ℝ) < d2 ∧ d2 < (1 : ℝ) ∧
    ∃ (X3 : ℕ), ∀ (X : ℕ), X3 ≤ X →
      let z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt X))))
      ∀ (H : ℕ), X ≤ H ^ (2 : ℕ) → H ≤ X →
        @Finset.sum ℕ ℝ _ ((Finset.Icc (X + (3 : ℕ) * H / (4 : ℕ) + (1 : ℕ)) (X + (7 : ℕ) * H / (8 : ℕ))).filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ)))
          (fun n => (max (0 : ℝ) (c2 *
            (((Finset.range (n + (1 : ℕ))).filter (fun p =>
              Nat.Prime p ∧ z < (p + (2 : ℕ)).minFac ∧
              Nat.Prime (n - p) ∧ z < (n - p + (2 : ℕ)).minFac)).card : ℝ) -
            (((Finset.range (n + (1 : ℕ))).filter (fun p =>
              (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
              Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))).card : ℝ))) ^ (2 : ℕ))
        ≤ (H : ℝ) ^ ((1 : ℝ) - d2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (4 : ℕ)) ^ (2 : ℕ))
  : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ∀ (x5 : ℕ), x3 ≤ x5 ^ (2 : ℕ) → x5 ≤ x3 → ↑{x8 ∈ Finset.Icc (x3 + (3 : ℕ) * x5 / (4 : ℕ) + (1 : ℕ)) (x3 + (7 : ℕ) * x5 / (8 : ℕ)) | x8 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x9 ∈ Finset.range (x8 + (1 : ℕ)), (Nat.Prime x9 ∧ (x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x8 - x9) ∧ (x8 - x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 8 : ℝ) * ↑x5 ^ ((1 : ℝ) - x1)) := by
  rcases h₁ with ⟨c0, hc0_pos, X1, hX1⟩
  rcases h₂ with ⟨c1, hc1_pos, d1, hd1_pos, hd1_lt, X2, hX2⟩
  rcases h₃ with ⟨c2, hc2_pos, d2, hd2_pos, hd2_lt, X3, hX3⟩
  set x1 : ℝ := min d1 d2 / 2
  have hx1_pos : 0 < x1 := by positivity
  have hx1_lt : x1 < 1 := by simp only [x1]; linarith [min_le_left d1 d2]
  set C : ℝ := (2 * c2 ^ (2 : ℕ) + 2) / (c0 * c1 * c2) ^ (2 : ℕ)
  have hC_pos : 0 < C := by positivity
  set X0 : ℕ := max 3 (Nat.ceil ((8 * C) ^ (2 / x1)))
  refine ⟨x1, hx1_pos, hx1_lt, max X1 (max X2 (max X3 X0)), ?_⟩
  intro x3 hx3 x5 hx3_le hx5_le
  have hX1_le : X1 ≤ x3 := le_trans (le_max_left _ _) hx3
  have hX2_le : X2 ≤ x3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx3
  have hX3_le : X3 ≤ x3 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx3
  have hX0_le : X0 ≤ x3 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx3
  have h3_le : 3 ≤ x3 := le_trans (le_max_left _ _) hX0_le
  have hceil_le : Nat.ceil ((8 * C) ^ (2 / x1)) ≤ x3 := le_trans (le_max_right _ _) hX0_le
  have hx3_gt_one : (1 : ℝ) < (x3 : ℝ) := by exact_mod_cast (by omega : 1 < x3)
  have hlog_pos : 0 < Real.log (x3 : ℝ) := Real.log_pos hx3_gt_one
  set T : ℝ := (x3 : ℝ) / (Real.log (x3 : ℝ)) ^ (4 : ℕ)
  have hT_pos : 0 < T := by positivity
  have hT2_pos : 0 < T ^ (2 : ℕ) := by positivity
  set z : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt x3))))
  set I : Finset ℕ := Finset.Icc (x3 + (3 : ℕ) * x5 / (4 : ℕ) + (1 : ℕ)) (x3 + (7 : ℕ) * x5 / (8 : ℕ))
  set S : Finset ℕ := I.filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ))
  set E : Finset ℕ := I.filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ) ∧
    ¬∃ x9 ∈ Finset.range (n + (1 : ℕ)),
      (Nat.Prime x9 ∧ (x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      Nat.Prime (n - x9) ∧ (n - x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))
  let Q : ℕ → ℝ := fun n =>
    (((Finset.range (n + (1 : ℕ))).filter (fun m =>
      z < m.minFac ∧ z < (m + (2 : ℕ)).minFac ∧
      z < (n - m).minFac ∧ z < (n - m + (2 : ℕ)).minFac)).card : ℝ)
  let P : ℕ → ℝ := fun n =>
    (((Finset.range (n + (1 : ℕ))).filter (fun p =>
      Nat.Prime p ∧ z < (p + (2 : ℕ)).minFac ∧
      Nat.Prime (n - p) ∧ z < (n - p + (2 : ℕ)).minFac)).card : ℝ)
  let R : ℕ → ℝ := fun n =>
    (((Finset.range (n + (1 : ℕ))).filter (fun p =>
      (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))).card : ℝ)
  have hE_sub : E ⊆ S := by
    intro n hn
    simp only [E, S, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  have hpoint : ∀ n ∈ E,
      (c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ) ≤
        2 * c2 ^ (2 : ℕ) * (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) +
        2 * (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) := by
    intro n hn
    simp only [E, I, Finset.mem_filter, Finset.mem_Icc] at hn
    have hxn_lo : x3 ≤ n := by omega
    have hxn_hi : n ≤ 2 * x3 := by omega
    have hQn : c0 * T ≤ Q n := hX1 x3 hX1_le n hxn_lo hxn_hi hn.2.1
    have hRn : R n = 0 := by
      have hcard : ((Finset.range (n + (1 : ℕ))).filter (fun p =>
          (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hbad
        exact hn.2.2 ⟨p, hp, hbad⟩
      simp only [R, hcard, Nat.cast_zero]
    set a : ℝ := max (0 : ℝ) (c1 * Q n - P n)
    set b : ℝ := max (0 : ℝ) (c2 * P n - R n)
    have hle1 : c1 * Q n - P n ≤ a := le_max_right _ _
    have hle2 : c2 * P n - R n ≤ b := le_max_right _ _
    have hlin : c0 * c1 * c2 * T ≤ c2 * a + b := by
      have h1 : c0 * c1 * c2 * T ≤ c1 * c2 * Q n := by
        have hmul := mul_le_mul_of_nonneg_left hQn (by positivity : 0 ≤ c1 * c2)
        linarith
      have h2 : c2 * (c1 * Q n - P n) ≤ c2 * a :=
        mul_le_mul_of_nonneg_left hle1 (le_of_lt hc2_pos)
      linarith
    have hlhs_nonneg : 0 ≤ c0 * c1 * c2 * T := by positivity
    have hsq : (c0 * c1 * c2 * T) ^ (2 : ℕ) ≤ (c2 * a + b) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hlhs_nonneg hlin 2
    have hcs : (c2 * a + b) ^ (2 : ℕ) ≤ 2 * (c2 * a) ^ (2 : ℕ) + 2 * b ^ (2 : ℕ) := by
      nlinarith [sq_nonneg (c2 * a - b)]
    nlinarith
  have hE_sum : (E.card : ℝ) * ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ)) ≤
      2 * c2 ^ (2 : ℕ) * ∑ n ∈ S, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) +
      2 * ∑ n ∈ S, (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) := by
    have h1 : (E.card : ℝ) * ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ)) =
        ∑ _n ∈ E, ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ _n ∈ E, ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ)) ≤
        2 * c2 ^ (2 : ℕ) * ∑ n ∈ E, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) +
        2 * ∑ n ∈ E, (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) := by
      calc ∑ _n ∈ E, ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ))
          ≤ ∑ n ∈ E, (2 * c2 ^ (2 : ℕ) * (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) +
              2 * (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ)) := Finset.sum_le_sum hpoint
        _ = (∑ n ∈ E, 2 * c2 ^ (2 : ℕ) * (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ)) +
            (∑ n ∈ E, 2 * (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ)) := Finset.sum_add_distrib
        _ = 2 * c2 ^ (2 : ℕ) * ∑ n ∈ E, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) +
            2 * ∑ n ∈ E, (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
    have hsub1 : ∑ n ∈ E, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) ≤
        ∑ n ∈ S, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => sq_nonneg _)
    have hsub2 : ∑ n ∈ E, (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) ≤
        ∑ n ∈ S, (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => sq_nonneg _)
    have hmul1 : 2 * c2 ^ (2 : ℕ) * ∑ n ∈ E, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) ≤
        2 * c2 ^ (2 : ℕ) * ∑ n ∈ S, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hsub1 (by positivity)
    linarith
  have hx5_ge_one : (1 : ℝ) ≤ (x5 : ℝ) := by
    have hx5_ne : x5 ≠ 0 := by
      intro h0
      rw [h0] at hx3_le
      omega
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx5_ne)
  have hx5_pos : (0 : ℝ) < (x5 : ℝ) := lt_of_lt_of_le zero_lt_one hx5_ge_one
  have hS1 : ∑ n ∈ S, (max (0 : ℝ) (c1 * Q n - P n)) ^ (2 : ℕ) ≤
      (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * T ^ (2 : ℕ) := by
    have hb := hX2 x3 hX2_le x5 hx3_le hx5_le
    have hexp : (x5 : ℝ) ^ ((1 : ℝ) - d1) ≤ (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) :=
      Real.rpow_le_rpow_of_exponent_le hx5_ge_one (by simp only [x1]; linarith [min_le_left d1 d2])
    exact le_trans hb (mul_le_mul_of_nonneg_right hexp (le_of_lt hT2_pos))
  have hS2 : ∑ n ∈ S, (max (0 : ℝ) (c2 * P n - R n)) ^ (2 : ℕ) ≤
      (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * T ^ (2 : ℕ) := by
    have hb := hX3 x3 hX3_le x5 hx3_le hx5_le
    have hexp : (x5 : ℝ) ^ ((1 : ℝ) - d2) ≤ (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) :=
      Real.rpow_le_rpow_of_exponent_le hx5_ge_one (by simp only [x1]; linarith [min_le_right d1 d2])
    exact le_trans hb (mul_le_mul_of_nonneg_right hexp (le_of_lt hT2_pos))
  have hE_bound1 : (E.card : ℝ) * ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ)) ≤
      (2 * c2 ^ (2 : ℕ) + 2) * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * T ^ (2 : ℕ) := by
    have hm1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ 2 * c2 ^ (2 : ℕ))
    linarith
  have hdenom_pos : 0 < (c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ) := by positivity
  have hE_C : (E.card : ℝ) ≤ C * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) := by
    have hrw : (2 * c2 ^ (2 : ℕ) + 2) * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * T ^ (2 : ℕ) =
        (C * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1)) * ((c0 * c1 * c2) ^ (2 : ℕ) * T ^ (2 : ℕ)) := by
      simp only [C]
      have hne : (c0 * c1 * c2) ^ (2 : ℕ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hrw] at hE_bound1
    exact le_of_mul_le_mul_right hE_bound1 hdenom_pos
  have hx5_pow_ge : 8 * C ≤ (x5 : ℝ) ^ x1 := by
    have h1 : (8 * C) ^ (2 / x1) ≤ (x3 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
    have h2 : (x3 : ℝ) ≤ (x5 : ℝ) ^ (2 : ℕ) := by exact_mod_cast hx3_le
    have h3 : (8 * C) ^ (2 / x1) ≤ (x5 : ℝ) ^ (2 : ℕ) := le_trans h1 h2
    have h4 : ((8 * C) ^ (2 / x1)) ^ (x1 / 2) ≤ ((x5 : ℝ) ^ (2 : ℕ)) ^ (x1 / 2) :=
      Real.rpow_le_rpow (by positivity) h3 (by positivity)
    have h_lhs : ((8 * C) ^ (2 / x1)) ^ (x1 / 2) = 8 * C := by
      rw [← Real.rpow_mul (by positivity)]
      have h_exp : (2 / x1) * (x1 / 2) = 1 := by field_simp
      rw [h_exp, Real.rpow_one]
    have h_rhs : ((x5 : ℝ) ^ (2 : ℕ)) ^ (x1 / 2) = (x5 : ℝ) ^ x1 := by
      rw [← Real.rpow_natCast (x5 : ℝ) 2, ← Real.rpow_mul (le_of_lt hx5_pos)]
      have h_exp : ((2 : ℕ) : ℝ) * (x1 / 2) = x1 := by norm_num; ring
      rw [h_exp]
    linarith
  have h_split : (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * (x5 : ℝ) ^ x1 = (x5 : ℝ) ^ ((1 : ℝ) - x1) := by
    rw [← Real.rpow_add hx5_pos]
    congr 1
    ring
  have h_nonneg : 0 ≤ (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) := by positivity
  have h_eight : 8 * (C * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1)) ≤ (x5 : ℝ) ^ ((1 : ℝ) - x1) := by
    calc 8 * (C * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1))
        = (8 * C) * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) := by ring
      _ ≤ (x5 : ℝ) ^ x1 * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) :=
          mul_le_mul_of_nonneg_right hx5_pow_ge h_nonneg
      _ = (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * (x5 : ℝ) ^ x1 := mul_comm _ _
      _ = (x5 : ℝ) ^ ((1 : ℝ) - x1) := h_split
  change (E.card : ℝ) ≤ (1 / 8 : ℝ) * (x5 : ℝ) ^ ((1 : ℝ) - x1)
  linarith
