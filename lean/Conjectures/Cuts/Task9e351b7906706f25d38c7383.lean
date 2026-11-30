import Mathlib

theorem Conjectures.Cuts.Task9e351b7906706f25d38c7383 : (∀ (x1 x2 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     (7 : ℕ) ≤ x2 →       x2 ≤ (10 : ℕ) →         have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));         have x7 : ℝ := ↑(x6 - (2 : ℕ));         have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);         have x9 : ℕ → ℝ := fun (x9 : ℕ) => if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);         have x10 : ℕ → ℝ := fun (x10 : ℕ) => ArithmeticFunction.vonMangoldt x10;         have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x1) ^ (2 : ℕ);         have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, x9 x13 * x9 (x12 - x13) * x11 x13 * x11 (x12 - x13);         have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ Finset.Ico (1 : ℕ) x13, x10 x14 * x10 (x13 - x14) * x11 x14 * x11 (x13 - x14);         have x14 : ℕ → ℝ := fun (x14 : ℕ) => ↑(x2.choose x14) * (-1 / 5 : ℝ) ^ x14 / (4 / 5 : ℝ) ^ x2;         have x15 : ℝ := ∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), x14 x15 * ∑ x16 : Fin ((12 : ℕ) - x15) → Fin x6, (∏ x17 : Fin ((12 : ℕ) - x15), x8 (↑(x16 x17) + (1 : ℕ)) / x7) * if ∑ x17 : Fin ((12 : ℕ) - x15), (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ)) < x1 then x12 (x1 - ∑ x17 : Fin ((12 : ℕ) - x15), (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ))) else (0 : ℝ);         have x16 : ℝ := ∑ x16 ∈ Finset.range (x2 + (1 : ℕ)), x14 x16 * ∑ x17 : Fin ((12 : ℕ) - x16) → Fin x6, (∏ x18 : Fin ((12 : ℕ) - x16), x8 (↑(x17 x18) + (1 : ℕ)) / x7) * if ∑ x18 : Fin ((12 : ℕ) - x16), (2 : ℕ) ^ (↑(x17 x18) + (1 : ℕ)) < x1 then x13 (x1 - ∑ x18 : Fin ((12 : ℕ) - x16), (2 : ℕ) ^ (↑(x17 x18) + (1 : ℕ))) else (0 : ℝ);         |x16 - x15| ≤ ↑x1 / (1000 : ℝ)) := by
  intro N d hN hd7 hd10
  let L : ℕ := Nat.log 2 (101 * N / 800)
  let Le : ℝ := ((L - 2 : ℕ) : ℝ)
  let wf : ℕ → ℝ := fun m =>
    if m = 1 ∨ m = L then (1 / 3 : ℝ) else if m = 2 ∨ m + 1 = L then (2 / 3 : ℝ) else 1
  let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
  let lam : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
  let cnt_th : ℕ → ℝ := fun M =>
    ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
  let cnt_lam : ℕ → ℝ := fun M =>
    ∑ n ∈ Finset.Ico 1 M, lam n * lam (M - n) * w n * w (M - n)
  let c : ℕ → ℝ := fun r => (d.choose r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d
  let W_th : ℝ := ∑ r ∈ Finset.range (d + 1), c r *
    ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
      if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
      then cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) else 0
  let W_lam : ℝ := ∑ r ∈ Finset.range (d + 1), c r *
    ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
      if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
      then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) else 0
  have hN1022 : 10 ^ 22 ≤ N := by omega
  have hNR_ge : (10 : ℝ) ^ 22 ≤ (N : ℝ) := by exact_mod_cast hN1022
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNR_ge2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hL71 : 71 ≤ L := by
    dsimp only [L]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have hLe_pos : (0 : ℝ) < Le := by
    dsimp only [Le]
    exact_mod_cast (show 0 < L - 2 by omega)
  have hwf_bounds : ∀ m : ℕ, 0 ≤ wf m ∧ wf m ≤ 1 := by
    intro m
    dsimp only [wf]
    split_ifs <;> norm_num
  have h_one_sum_le : (∑ m : Fin L, wf ((m : ℕ) + 1) / Le) ≤ (105 / 100 : ℝ) := by
    have h1 : (∑ m : Fin L, wf ((m : ℕ) + 1) / Le) ≤ ∑ _m : Fin L, (1 : ℝ) / Le := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact div_le_div_of_nonneg_right (hwf_bounds _).2 hLe_pos.le
    have h2 : (∑ _m : Fin L, (1 : ℝ) / Le) = (L : ℝ) / Le := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have hL71r : (71 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL71
    have hLe_eq : Le = (L : ℝ) - 2 := by
      dsimp only [Le]
      rw [Nat.cast_sub (by omega : 2 ≤ L)]
      norm_num
    have h3 : (L : ℝ) / Le ≤ (105 / 100 : ℝ) := by
      rw [div_le_iff₀ hLe_pos, hLe_eq]
      linarith
    linarith
  have h_one_sum_nonneg : 0 ≤ ∑ m : Fin L, wf ((m : ℕ) + 1) / Le := by
    refine Finset.sum_nonneg fun m _ => div_nonneg (hwf_bounds _).1 hLe_pos.le
  have h_weight_sum_le : ∀ k : ℕ, k ≤ 12 →
      (∑ m : Fin k → Fin L, ∏ i : Fin k, wf ((m i : ℕ) + 1) / Le) ≤ 2 := by
    intro k hk
    have hfact :
        (∑ m : Fin k → Fin L, ∏ i : Fin k, wf ((m i : ℕ) + 1) / Le) =
          (∑ m : Fin L, wf ((m : ℕ) + 1) / Le) ^ k := by
      have h1 : (∑ m : Fin L, wf ((m : ℕ) + 1) / Le) ^ k =
          ∏ _i : Fin k, ∑ m : Fin L, wf ((m : ℕ) + 1) / Le := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [h1, Fintype.prod_sum]
    rw [hfact]
    have hpow1 :
        (∑ m : Fin L, wf ((m : ℕ) + 1) / Le) ^ k ≤ (105 / 100 : ℝ) ^ k :=
      pow_le_pow_left₀ h_one_sum_nonneg h_one_sum_le k
    have hpow2 : (105 / 100 : ℝ) ^ k ≤ (105 / 100 : ℝ) ^ 12 :=
      pow_le_pow_right₀ (by norm_num) hk
    have hpow3 : (105 / 100 : ℝ) ^ 12 ≤ (2 : ℝ) := by norm_num
    linarith
  have h_c_sum_le : (∑ r ∈ Finset.range (d + 1), |c r|) ≤ 60 := by
    have habs : ∀ r ∈ Finset.range (d + 1),
        |c r| = ((d.choose r : ℝ) * (1 / 5 : ℝ) ^ r * (1 : ℝ) ^ (d - r)) / (4 / 5 : ℝ) ^ d := by
      intro r _
      dsimp only [c]
      rw [abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
      have h1 : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
      have h2 : |(4 / 5 : ℝ)| = 4 / 5 := by norm_num
      rw [h1, h2, one_pow, mul_one]
    rw [Finset.sum_congr rfl habs, ← Finset.sum_div]
    have hbinom :
        (∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ) * (1 / 5 : ℝ) ^ r * (1 : ℝ) ^ (d - r)) =
          ((1 / 5 : ℝ) + 1) ^ d := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbinom, ← div_pow]
    have hdiv : ((1 / 5 : ℝ) + 1) / (4 / 5 : ℝ) = 3 / 2 := by norm_num
    rw [hdiv]
    calc
      (3 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) hd10
      _ ≤ 60 := by norm_num
  have hth_nonneg : ∀ n : ℕ, 0 ≤ th n := by
    intro n
    dsimp only [th]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hth_le_lam : ∀ n : ℕ, th n ≤ lam n := by
    intro n
    dsimp only [th, lam]
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hlam_le_log : ∀ n : ℕ, 1 ≤ n → n < N → lam n ≤ Real.log (N : ℝ) := by
    intro n hn1 hnN
    calc
      lam n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN.le)
  have hw_bounds : ∀ n : ℕ, 0 ≤ w n ∧ w n ≤ 1 := by
    intro n
    dsimp only [w]
    exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hpsi_eq : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Ioc 0 N, lam n := by
    rw [Chebyshev.psi, Nat.floor_natCast]
  have htheta_eq : Chebyshev.theta (N : ℝ) = ∑ n ∈ Finset.Ioc 0 N, th n := by
    rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  have hpsi_sub_theta_le :
      Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    set K : ℕ := ⌊Real.log (N : ℝ) / Real.log 2⌋₊
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hKle : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogN_nonneg hlog2_pos.le)
    have hdiff : Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) =
        ∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hNR_ge2]
      ring
    rw [hdiff]
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        Chebyshev.theta ((N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * Real.sqrt (N : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hkpos (by norm_num)]
        linarith
      calc
        Chebyshev.theta ((N : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
          ≤ Real.log 4 * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hNR_pos.le _)
        _ ≤ Real.log 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        _ = Real.log 4 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hcard : ((Finset.Icc 2 K).card : ℝ) ≤ (K : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show K + 1 - 2 ≤ K by omega)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    calc
      (∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((N : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ Finset.Icc 2 K, Real.log 4 * Real.sqrt (N : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 K).card : ℝ) * (Real.log 4 * Real.sqrt (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log (N : ℝ) / Real.log 2) * (Real.log 4 * Real.sqrt (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (hcard.trans hKle) ?_
          exact mul_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          rw [hlog4]
          field_simp [hlog2_pos.ne']
  have hcnt_diff : ∀ M : ℕ, M ≤ N →
      |cnt_lam M - cnt_th M| ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    intro M hMN
    have hsub : cnt_lam M - cnt_th M =
        ∑ n ∈ Finset.Ico 1 M,
          (lam n * lam (M - n) - th n * th (M - n)) * (w n * w (M - n)) := by
      dsimp only [cnt_lam, cnt_th]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hterm_nonneg : ∀ n ∈ Finset.Ico 1 M,
        0 ≤ (lam n * lam (M - n) - th n * th (M - n)) * (w n * w (M - n)) := by
      intro n _
      refine mul_nonneg ?_ (mul_nonneg (hw_bounds n).1 (hw_bounds (M - n)).1)
      have hmul : th n * th (M - n) ≤ lam n * lam (M - n) :=
        mul_le_mul (hth_le_lam n) (hth_le_lam (M - n)) (hth_nonneg (M - n))
          ((hth_nonneg n).trans (hth_le_lam n))
      linarith
    have hterm_le : ∀ n ∈ Finset.Ico 1 M,
        (lam n * lam (M - n) - th n * th (M - n)) * (w n * w (M - n)) ≤
          Real.log (N : ℝ) * (lam n - th n) + Real.log (N : ℝ) * (lam (M - n) - th (M - n)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnM : n < M := (Finset.mem_Ico.mp hn).2
      have hMn1 : 1 ≤ M - n := by omega
      have hMnN : M - n < N := by omega
      have hnN : n < N := by omega
      have hww_le : w n * w (M - n) ≤ 1 := by
        calc
          w n * w (M - n) ≤ 1 * 1 :=
            mul_le_mul (hw_bounds n).2 (hw_bounds (M - n)).2 (hw_bounds (M - n)).1 (by norm_num)
          _ = 1 := by norm_num
      have hdiff_nonneg : 0 ≤ lam n * lam (M - n) - th n * th (M - n) := by
        have hmul : th n * th (M - n) ≤ lam n * lam (M - n) :=
          mul_le_mul (hth_le_lam n) (hth_le_lam (M - n)) (hth_nonneg (M - n))
            ((hth_nonneg n).trans (hth_le_lam n))
        linarith
      have hdiff_le : lam n * lam (M - n) - th n * th (M - n) ≤
          Real.log (N : ℝ) * (lam n - th n) + Real.log (N : ℝ) * (lam (M - n) - th (M - n)) := by
        have hid : lam n * lam (M - n) - th n * th (M - n) =
            (lam n - th n) * lam (M - n) + th n * (lam (M - n) - th (M - n)) := by ring
        rw [hid]
        have ha : (lam n - th n) * lam (M - n) ≤ (lam n - th n) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left (hlam_le_log (M - n) hMn1 hMnN)
            (sub_nonneg.mpr (hth_le_lam n))
        have hb : th n * (lam (M - n) - th (M - n)) ≤
            Real.log (N : ℝ) * (lam (M - n) - th (M - n)) :=
          mul_le_mul_of_nonneg_right ((hth_le_lam n).trans (hlam_le_log n hn1 hnN))
            (sub_nonneg.mpr (hth_le_lam (M - n)))
        linarith
      calc
        (lam n * lam (M - n) - th n * th (M - n)) * (w n * w (M - n))
          ≤ (lam n * lam (M - n) - th n * th (M - n)) * 1 :=
            mul_le_mul_of_nonneg_left hww_le hdiff_nonneg
        _ = lam n * lam (M - n) - th n * th (M - n) := mul_one _
        _ ≤ _ := hdiff_le
    have hsymm :
        (∑ n ∈ Finset.Ico 1 M, (lam (M - n) - th (M - n))) =
          ∑ n ∈ Finset.Ico 1 M, (lam n - th n) := by
      refine Finset.sum_bij (fun n _ => M - n) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Ico] at hn ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro b hb
        refine ⟨M - b, ?_, ?_⟩
        · rw [Finset.mem_Ico] at hb ⊢
          omega
        · rw [Finset.mem_Ico] at hb
          omega
      · intro n _
        rfl
    have hsum_le_psi :
        (∑ n ∈ Finset.Ico 1 M, (lam n - th n)) ≤
          Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
      rw [hpsi_eq, htheta_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn
        rw [Finset.mem_Ico] at hn
        rw [Finset.mem_Ioc]
        omega
      · intro n _ _
        exact sub_nonneg.mpr (hth_le_lam n)
    have hnonneg : 0 ≤ cnt_lam M - cnt_th M := by
      rw [hsub]
      exact Finset.sum_nonneg hterm_nonneg
    rw [abs_of_nonneg hnonneg, hsub]
    calc
      (∑ n ∈ Finset.Ico 1 M,
          (lam n * lam (M - n) - th n * th (M - n)) * (w n * w (M - n)))
        ≤ ∑ n ∈ Finset.Ico 1 M,
            (Real.log (N : ℝ) * (lam n - th n) +
              Real.log (N : ℝ) * (lam (M - n) - th (M - n))) :=
          Finset.sum_le_sum hterm_le
      _ = Real.log (N : ℝ) * (∑ n ∈ Finset.Ico 1 M, (lam n - th n)) +
            Real.log (N : ℝ) * (∑ n ∈ Finset.Ico 1 M, (lam (M - n) - th (M - n))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * Real.log (N : ℝ) * (∑ n ∈ Finset.Ico 1 M, (lam n - th n)) := by
          rw [hsymm]
          ring
      _ ≤ 2 * Real.log (N : ℝ) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsum_le_psi (by positivity)
      _ ≤ 2 * Real.log (N : ℝ) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpsi_sub_theta_le (by positivity)
      _ = 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
  have hW_diff_le : |W_lam - W_th| ≤ 480 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have hB_nonneg : 0 ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
    have hW_sub : W_lam - W_th =
        ∑ r ∈ Finset.range (d + 1), c r *
          ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
            if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
            then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) -
              cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))
            else 0 := by
      dsimp only [W_lam, W_th]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hW_sub]
    calc
      |∑ r ∈ Finset.range (d + 1), c r *
          ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
            if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
            then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) -
              cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))
            else 0|
        ≤ ∑ r ∈ Finset.range (d + 1),
            |c r *
              ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
                if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
                then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) -
                  cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))
                else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (d + 1),
            |c r| * (2 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc
            |∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
                if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
                then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) -
                  cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))
                else 0|
              ≤ ∑ m : Fin (12 - r) → Fin L,
                  |(∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
                    if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
                    then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) -
                      cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))
                    else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ m : Fin (12 - r) → Fin L,
                  (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
                    (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hprod_nn : 0 ≤ ∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le :=
                  Finset.prod_nonneg fun i _ => div_nonneg (hwf_bounds _).1 hLe_pos.le
                rw [abs_mul, abs_of_nonneg hprod_nn]
                refine mul_le_mul_of_nonneg_left ?_ hprod_nn
                split_ifs with hlt
                · exact hcnt_diff _ (Nat.sub_le _ _)
                · simpa using hB_nonneg
            _ = (∑ m : Fin (12 - r) → Fin L, ∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
                  (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
                rw [← Finset.sum_mul]
            _ ≤ 2 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (h_weight_sum_le (12 - r) (Nat.sub_le 12 r)) hB_nonneg
      _ = (∑ r ∈ Finset.range (d + 1), |c r|) *
            (2 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
          rw [← Finset.sum_mul]
      _ ≤ 60 * (2 * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right h_c_sum_le (by positivity)
      _ = 480 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
  have hfinal_num : 480 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) / 1000 := by
    let y1 : ℝ := Real.sqrt (N : ℝ)
    let y2 : ℝ := Real.sqrt y1
    let y3 : ℝ := Real.sqrt y2
    let y : ℝ := Real.sqrt y3
    have hy1_pos : 0 < y1 := Real.sqrt_pos.mpr hNR_pos
    have hy2_pos : 0 < y2 := Real.sqrt_pos.mpr hy1_pos
    have hy3_pos : 0 < y3 := Real.sqrt_pos.mpr hy2_pos
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hy3_pos
    have hy1_sq : y1 ^ 2 = (N : ℝ) := Real.sq_sqrt hNR_pos.le
    have hy2_sq : y2 ^ 2 = y1 := Real.sq_sqrt hy1_pos.le
    have hy3_sq : y3 ^ 2 = y2 := Real.sq_sqrt hy2_pos.le
    have hy_sq : y ^ 2 = y3 := Real.sq_sqrt hy3_pos.le
    have hy8 : y ^ 8 = y1 := by
      calc
        y ^ 8 = ((y ^ 2) ^ 2) ^ 2 := by ring
        _ = (y3 ^ 2) ^ 2 := by rw [hy_sq]
        _ = y2 ^ 2 := by rw [hy3_sq]
        _ = y1 := hy2_sq
    have hy16 : y ^ 16 = (N : ℝ) := by
      calc
        y ^ 16 = (y ^ 8) ^ 2 := by ring
        _ = y1 ^ 2 := by rw [hy8]
        _ = (N : ℝ) := hy1_sq
    have hlog_le : Real.log (N : ℝ) ≤ 16 * y := by
      rw [← hy16, Real.log_pow]
      have hlogy : Real.log y ≤ y := by
        linarith [Real.log_le_sub_one_of_pos hy_pos]
      push_cast
      linarith
    have hlog_sq : Real.log (N : ℝ) ^ 2 ≤ 256 * y ^ 2 := by
      have h1 : Real.log (N : ℝ) ^ 2 ≤ (16 * y) ^ 2 :=
        pow_le_pow_left₀ hlogN_nonneg hlog_le 2
      linarith
    have hy6_ge : (122880000 : ℝ) ≤ y ^ 6 := by
      have hpow8 : (122880000 : ℝ) ^ 8 ≤ (y ^ 6) ^ 8 := by
        calc
          (122880000 : ℝ) ^ 8 ≤ ((10 : ℝ) ^ 22) ^ 3 := by norm_num
          _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hNR_ge 3
          _ = (y ^ 16) ^ 3 := by rw [hy16]
          _ = (y ^ 6) ^ 8 := by ring
      exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) hpow8
    have h480k : 480000 * Real.log (N : ℝ) ^ 2 ≤ y1 := by
      calc
        480000 * Real.log (N : ℝ) ^ 2 ≤ 480000 * (256 * y ^ 2) := by linarith
        _ = 122880000 * y ^ 2 := by ring
        _ ≤ y ^ 6 * y ^ 2 := mul_le_mul_of_nonneg_right hy6_ge (by positivity)
        _ = y ^ 8 := by ring
        _ = y1 := hy8
    have hmul : 480000 * y1 * Real.log (N : ℝ) ^ 2 ≤ y1 * y1 := by
      calc
        480000 * y1 * Real.log (N : ℝ) ^ 2 = y1 * (480000 * Real.log (N : ℝ) ^ 2) := by ring
        _ ≤ y1 * y1 := mul_le_mul_of_nonneg_left h480k hy1_pos.le
    have hy1y1 : y1 * y1 = (N : ℝ) := by
      rw [← sq, hy1_sq]
    change 480 * y1 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) / 1000
    linarith
  have hgoal : |W_lam - W_th| ≤ (N : ℝ) / 1000 := hW_diff_le.trans hfinal_num
  exact hgoal
