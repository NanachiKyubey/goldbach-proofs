import Mathlib

-- child 1 zh: 对所有满足短窗下限的二进窗长，证明从零开始的陈氏表示计数下界。
-- child 1 en: Prove the zero-start Chen count lower bound for widths that are powers of two and meet the short-window threshold.
-- child 2 zh: 对每个充分大偶数，仅在最短合法窗长，也就是阈值向上取整处，证明相同形式的下界。
-- child 2 en: For each sufficiently large even target prove the same form of lower bound at its shortest legal width, the ceiling of the threshold.

theorem Conjectures.Cuts.Cut2432e52ebb299fb461c14e52
    (dyadic :
      let C₀ : ℝ := ∏' p : ℕ,
        if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N j : ℕ, T ≤ N → Even N →
        let W : ℕ := 2 ^ j
        W ≤ N → (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (W : ℝ) →
        let S : Finset ℕ := (Finset.Icc 0 W).filter (fun p =>
          p.Prime ∧ ((N - p).Prime ∨ (N - p).minFac.Prime ∧
            ((N - p) / (N - p).minFac).Prime))
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)
        c * C₀ * D * (W : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (S.card : ℝ))
    (shortest :
      let C₀ : ℝ := ∏' p : ℕ,
        if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
        let W : ℕ := ⌈(N : ℝ) ^ (817 / 1000 : ℝ)⌉₊
        W ≤ N →
        let S : Finset ℕ := (Finset.Icc 0 W).filter (fun p =>
          p.Prime ∧ ((N - p).Prime ∨ (N - p).minFac.Prime ∧
            ((N - p) / (N - p).minFac).Prime))
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)
        c * C₀ * D * (W : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (S.card : ℝ)) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (Nat.Prime (x4 - x13) ∨ Nat.Prime (x4 - x13).minFac ∧ Nat.Prime ((x4 - x13) / (x4 - x13).minFac))};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)) := by
  intro C₀
  obtain ⟨c₀, hc₀, T₀, bound₀⟩ := dyadic
  obtain ⟨c₁, hc₁, T₁, bound₁⟩ := shortest
  let c := min c₀ c₁ / 2
  have hc : 0 < c := half_pos (lt_min hc₀ hc₁)
  refine ⟨c, hc, max 1 (max T₀ T₁), ?_⟩
  intro N A H hN hEven hTwice hEnd hSize hA
  subst A
  intro S D
  have hT : max T₀ T₁ ≤ N := (le_max_right 1 _).trans hN
  have hT₀ : T₀ ≤ N := (le_max_left _ _).trans hT
  have hT₁ : T₁ ≤ N := (le_max_right _ _).trans hT
  have N_ge_one : 1 ≤ N := (le_max_left 1 _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N from N_ge_one)
  have H_ne_zero : H ≠ 0 := by
    have H_pos : (0 : ℝ) < (H : ℝ) := (Real.rpow_pos_of_pos hNpos _).trans_le hSize
    exact Nat.ne_of_gt (by exact_mod_cast H_pos)
  have H_le_N : H ≤ N := by omega
  let count := fun W : ℕ => (Finset.Icc 0 W).filter (fun p =>
    p.Prime ∧ ((N - p).Prime ∨ (N - p).minFac.Prime ∧ ((N - p) / (N - p).minFac).Prime))
  have count_eq : S = count H := by simp only [S, count, Nat.zero_add]
  rw [count_eq]
  have mono : Monotone (fun W => (count W).card) := by
    intro U V hUV
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hUV)
  let weight := C₀ * D / (Real.log (N : ℝ)) ^ 2
  have factor (a : ℝ) (W : ℕ) :
      a * C₀ * D * (W : ℝ) / (Real.log (N : ℝ)) ^ 2 = weight * (a * (W : ℝ)) := by
    dsimp only [weight]
    ring
  have liftBound {a : ℝ} (a_ge : min c₀ c₁ ≤ a) {W : ℕ} (W_le_H : W ≤ H)
      (H_le_two_W : H ≤ 2 * W)
      (estimate : a * C₀ * D * (W : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ((count W).card : ℝ)) :
      c * C₀ * D * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ((count H).card : ℝ) := by
    rw [factor] at estimate ⊢
    by_cases hWeight : 0 ≤ weight
    · have hWidth : (H : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast H_le_two_W
      have hScaled : c * (H : ℝ) ≤ a * (W : ℝ) := calc
        c * (H : ℝ) ≤ c * (2 * (W : ℝ)) := mul_le_mul_of_nonneg_left hWidth hc.le
        _ = min c₀ c₁ * (W : ℝ) := by dsimp only [c]; ring
        _ ≤ a * (W : ℝ) := mul_le_mul_of_nonneg_right a_ge (Nat.cast_nonneg W)
      have hCard : ((count W).card : ℝ) ≤ ((count H).card : ℝ) :=
        Nat.cast_le.mpr (mono W_le_H)
      exact (mul_le_mul_of_nonneg_left hScaled hWeight).trans (estimate.trans hCard)
    · have hNonpos : weight * (c * (H : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hWeight) (mul_nonneg hc.le (Nat.cast_nonneg H))
      exact hNonpos.trans (Nat.cast_nonneg _)
  let j := Nat.log 2 H
  let W := 2 ^ j
  have W_le_H : W ≤ H := Nat.pow_log_le_self 2 H_ne_zero
  have H_lt_two_W : H < 2 * W := by
    simpa only [W, j, Nat.succ_eq_add_one, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) H
  by_cases hDyadic : (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (W : ℝ)
  · exact liftBound (min_le_left _ _) W_le_H H_lt_two_W.le
      (bound₀ N j hT₀ hEven (W_le_H.trans H_le_N) hDyadic)
  · let U : ℕ := ⌈(N : ℝ) ^ (817 / 1000 : ℝ)⌉₊
    have U_le_H : U ≤ H := Nat.ceil_le.mpr hSize
    have W_le_U : W ≤ U := Nat.cast_le.mp
      ((lt_of_not_ge hDyadic).le.trans (Nat.le_ceil _))
    have H_le_two_U : H ≤ 2 * U := H_lt_two_W.le.trans (Nat.mul_le_mul_left 2 W_le_U)
    exact liftBound (min_le_right _ _) U_le_H H_le_two_U (bound₁ N hT₁ hEven (U_le_H.trans H_le_N))
