import Mathlib

-- Cut for L-goldbach-cut-d7d0f5c543d7a4b7315b7ae8 (from L-goldbach-chen-short-target-window).
-- References: arXiv:2508.16400v1 (Grimmelt-Teravainen), GitHub Discussions 5488 and 6249.
-- Bottleneck: trivial congruence bounds only give linear O(H) exceptions; power-saving H^(1-delta)
-- on sqrt(X) <= H <= X requires a short-interval sieve lower bound with L2 variance control.
-- Unlike prior depth 1-3 cuts that only bisected the target interval, this cut reformulates
-- the exception count as an L2 deficit below X / (log X)^5 and splits the window length H
-- into the critical sqrt(X)-scale regime (H^4 <= X^3) and the classical regime (X^3 <= H^4).
-- child 1 zh: 临界短窗尺度 (X <= H^2 且 H^4 <= X^3) 上，双陈表示数低于阈值 X/(log X)^5 的 L2 亏格受 H^(1-delta1) 控制。
-- child 1 en: On the critical short-window regime (X <= H^2 and H^4 <= X^3), the L2 deficit of double-Chen representations below X/(log X)^5 is bounded by H^(1-delta1) times the squared threshold.
-- child 2 zh: 较长短窗尺度 (X^3 <= H^4 且 H <= X) 上，双陈表示数低于阈值 X/(log X)^5 的 L2 亏格受 H^(1-delta2) 控制。
-- child 2 en: On the wider short-window regime (X^3 <= H^4 and H <= X), the L2 deficit of double-Chen representations below X/(log X)^5 is bounded by H^(1-delta2) times the squared threshold.

theorem Conjectures.Cuts.Cut7a5d2822f365e36fbcea0339
  (h₁ : ∃ (d1 : ℝ), (0 : ℝ) < d1 ∧ d1 < (1 : ℝ) ∧ ∃ (X1 : ℕ), ∀ (X : ℕ), X1 ≤ X →
    ∀ (H : ℕ), X ≤ H ^ (2 : ℕ) → H ^ (4 : ℕ) ≤ X ^ (3 : ℕ) →
      @Finset.sum ℕ ℝ _ ((Finset.Icc (X + (3 : ℕ) * H / (4 : ℕ) + (1 : ℕ)) (X + (7 : ℕ) * H / (8 : ℕ))).filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ)))
        (fun n => (max (0 : ℝ) ((X : ℝ) / (Real.log (X : ℝ)) ^ (5 : ℕ) -
          (((Finset.range (n + (1 : ℕ))).filter (fun p =>
            (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
            Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))).card : ℝ))) ^ (2 : ℕ))
      ≤ (H : ℝ) ^ ((1 : ℝ) - d1) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (5 : ℕ)) ^ (2 : ℕ))
  (h₂ : ∃ (d2 : ℝ), (0 : ℝ) < d2 ∧ d2 < (1 : ℝ) ∧ ∃ (X2 : ℕ), ∀ (X : ℕ), X2 ≤ X →
    ∀ (H : ℕ), X ^ (3 : ℕ) ≤ H ^ (4 : ℕ) → H ≤ X →
      @Finset.sum ℕ ℝ _ ((Finset.Icc (X + (3 : ℕ) * H / (4 : ℕ) + (1 : ℕ)) (X + (7 : ℕ) * H / (8 : ℕ))).filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ)))
        (fun n => (max (0 : ℝ) ((X : ℝ) / (Real.log (X : ℝ)) ^ (5 : ℕ) -
          (((Finset.range (n + (1 : ℕ))).filter (fun p =>
            (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
            Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))).card : ℝ))) ^ (2 : ℕ))
      ≤ (H : ℝ) ^ ((1 : ℝ) - d2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (5 : ℕ)) ^ (2 : ℕ))
  : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ∀ (x5 : ℕ), x3 ≤ x5 ^ (2 : ℕ) → x5 ≤ x3 → ↑{x8 ∈ Finset.Icc (x3 + (3 : ℕ) * x5 / (4 : ℕ) + (1 : ℕ)) (x3 + (7 : ℕ) * x5 / (8 : ℕ)) | x8 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x9 ∈ Finset.range (x8 + (1 : ℕ)), (Nat.Prime x9 ∧ (x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x8 - x9) ∧ (x8 - x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 8 : ℝ) * ↑x5 ^ ((1 : ℝ) - x1)) := by
  rcases h₁ with ⟨d1, hd1_pos, hd1_lt, X1, hX1⟩
  rcases h₂ with ⟨d2, hd2_pos, hd2_lt, X2, hX2⟩
  refine ⟨min d1 d2 / 2, by positivity, ?_, ?_⟩
  · linarith [min_le_left d1 d2]
  · set x1 : ℝ := min d1 d2 / 2
    have hx1_pos : 0 < x1 := by positivity
    set X0 : ℕ := max 3 (Nat.ceil ((8 : ℝ) ^ (2 / x1)))
    refine ⟨max X1 (max X2 X0), ?_⟩
    intro x3 hx3 x5 hx3_le hx5_le
    have hx1_le_x3 : X1 ≤ x3 := le_trans (le_max_left _ _) hx3
    have hx2_le_x3 : X2 ≤ x3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx3
    have hx0_le_x3 : X0 ≤ x3 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx3
    have h3_le_x3 : 3 ≤ x3 := le_trans (le_max_left _ _) hx0_le_x3
    have hceil_le_x3 : Nat.ceil ((8 : ℝ) ^ (2 / x1)) ≤ x3 :=
      le_trans (le_max_right _ _) hx0_le_x3
    have hx3_gt_one : (1 : ℝ) < (x3 : ℝ) := by
      exact_mod_cast (by omega : 1 < x3)
    have hlog_pos : 0 < Real.log (x3 : ℝ) := Real.log_pos hx3_gt_one
    set T : ℝ := (x3 : ℝ) / (Real.log (x3 : ℝ)) ^ (5 : ℕ)
    have hT_pos : 0 < T := by positivity
    have hT2_pos : 0 < T ^ (2 : ℕ) := by positivity
    set I : Finset ℕ := Finset.Icc (x3 + (3 : ℕ) * x5 / (4 : ℕ) + (1 : ℕ)) (x3 + (7 : ℕ) * x5 / (8 : ℕ))
    set S : Finset ℕ := I.filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ))
    set E : Finset ℕ := I.filter (fun n => Nat.mod n (6 : ℕ) = (4 : ℕ) ∧
      ¬∃ x9 ∈ Finset.range (n + (1 : ℕ)),
        (Nat.Prime x9 ∧ (x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
        Nat.Prime (n - x9) ∧ (n - x9 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))
    let R : ℕ → ℕ := fun n =>
      ((Finset.range (n + (1 : ℕ))).filter (fun p =>
        (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
        Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))).card
    have hE_sub : E ⊆ S := by
      intro n hn
      simp only [E, S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    have hE_sum : (E.card : ℝ) * T ^ (2 : ℕ) ≤
        ∑ n ∈ S, (max (0 : ℝ) (T - (R n : ℝ))) ^ (2 : ℕ) := by
      have h_eq : (E.card : ℝ) * T ^ (2 : ℕ) =
          ∑ n ∈ E, (max (0 : ℝ) (T - (R n : ℝ))) ^ (2 : ℕ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl ?_
        intro n hn
        simp only [E, Finset.mem_filter] at hn
        have hRn : R n = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hbad
          exact hn.2.2 ⟨p, hp, hbad⟩
        rw [hRn]
        simp only [Nat.cast_zero, sub_zero, max_eq_right (le_of_lt hT_pos)]
      rw [h_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg hE_sub ?_
      intro n _ _
      exact sq_nonneg _
    have hx5_ge_one : (1 : ℝ) ≤ (x5 : ℝ) := by
      have hx5_ne : x5 ≠ 0 := by
        intro h0
        rw [h0] at hx3_le
        omega
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx5_ne)
    have hx5_pos : (0 : ℝ) < (x5 : ℝ) := lt_of_lt_of_le zero_lt_one hx5_ge_one
    have hx5_pow_ge : (8 : ℝ) ≤ (x5 : ℝ) ^ x1 := by
      have h1 : (8 : ℝ) ^ (2 / x1) ≤ (x3 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le_x3)
      have h2 : (x3 : ℝ) ≤ (x5 : ℝ) ^ (2 : ℕ) := by exact_mod_cast hx3_le
      have h3 : (8 : ℝ) ^ (2 / x1) ≤ (x5 : ℝ) ^ (2 : ℕ) := le_trans h1 h2
      have h4 : ((8 : ℝ) ^ (2 / x1)) ^ (x1 / 2) ≤ ((x5 : ℝ) ^ (2 : ℕ)) ^ (x1 / 2) :=
        Real.rpow_le_rpow (by positivity) h3 (by positivity)
      have h_lhs : ((8 : ℝ) ^ (2 / x1)) ^ (x1 / 2) = 8 := by
        rw [← Real.rpow_mul (by norm_num)]
        have h_exp : (2 / x1) * (x1 / 2) = 1 := by field_simp
        rw [h_exp, Real.rpow_one]
      have h_rhs : ((x5 : ℝ) ^ (2 : ℕ)) ^ (x1 / 2) = (x5 : ℝ) ^ x1 := by
        rw [← Real.rpow_natCast (x5 : ℝ) 2, ← Real.rpow_mul (le_of_lt hx5_pos)]
        have h_exp : ((2 : ℕ) : ℝ) * (x1 / 2) = x1 := by norm_num; ring
        rw [h_exp]
      linarith
    have h_card_le : ∀ (di : ℝ), 2 * x1 ≤ di →
        ∑ n ∈ S, (max (0 : ℝ) (T - (R n : ℝ))) ^ (2 : ℕ) ≤
          (x5 : ℝ) ^ ((1 : ℝ) - di) * T ^ (2 : ℕ) →
        (E.card : ℝ) ≤ (1 / 8 : ℝ) * (x5 : ℝ) ^ ((1 : ℝ) - x1) := by
      intro di hdi h_bound
      have h_mul : (E.card : ℝ) * T ^ (2 : ℕ) ≤ (x5 : ℝ) ^ ((1 : ℝ) - di) * T ^ (2 : ℕ) :=
        le_trans hE_sum h_bound
      have h_div : (E.card : ℝ) ≤ (x5 : ℝ) ^ ((1 : ℝ) - di) :=
        le_of_mul_le_mul_right h_mul hT2_pos
      have h_exp : (x5 : ℝ) ^ ((1 : ℝ) - di) ≤ (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) :=
        Real.rpow_le_rpow_of_exponent_le hx5_ge_one (by linarith)
      have h_split : (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * (x5 : ℝ) ^ x1 = (x5 : ℝ) ^ ((1 : ℝ) - x1) := by
        rw [← Real.rpow_add hx5_pos]
        congr 1
        ring
      have h_nonneg : 0 ≤ (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) := by positivity
      have h_eight : 8 * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) ≤ (x5 : ℝ) ^ ((1 : ℝ) - x1) := by
        calc 8 * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1)
            ≤ (x5 : ℝ) ^ x1 * (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) :=
              mul_le_mul_of_nonneg_right hx5_pow_ge h_nonneg
          _ = (x5 : ℝ) ^ ((1 : ℝ) - 2 * x1) * (x5 : ℝ) ^ x1 := mul_comm _ _
          _ = (x5 : ℝ) ^ ((1 : ℝ) - x1) := h_split
      linarith
    rcases le_total (x5 ^ (4 : ℕ)) (x3 ^ (3 : ℕ)) with h_reg | h_reg
    · exact h_card_le d1 (by simp only [x1]; linarith [min_le_left d1 d2])
        (hX1 x3 hx1_le_x3 x5 hx3_le h_reg)
    · exact h_card_le d2 (by simp only [x1]; linarith [min_le_right d1 d2])
        (hX2 x3 hx2_le_x3 x5 h_reg hx5_le)
