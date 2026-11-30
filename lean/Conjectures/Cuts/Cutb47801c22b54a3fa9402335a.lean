import Mathlib
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7

-- child 1 zh: 在中段闭区间 10^12 到 10^19 上，切比雪夫函数 θ(t) 不超过 t 且 t − θ(t) 不超过 2√t（由 Büthe 2018 定理 2 给出）。
-- child 1 en: On the middle interval from 10^12 to 10^19, Chebyshev theta satisfies 0 <= t - theta(t) <= 2 sqrt(t) (from Buthe 2018 Theorem 2).
-- child 2 zh: 在尾段 t ≥ 10^19 上，切比雪夫函数满足 |θ(t) − t| ≤ 10^(−6) t / log t（由 Broadbent-Kadiri-Lumley-Ng-Wilk 2021 表 15 给出）。
-- child 2 en: On the tail t >= 10^19, Chebyshev theta satisfies |theta(t) - t| <= 10^(-6) t / log t (from Broadbent-Kadiri-Lumley-Ng-Wilk 2021 Table 15).

theorem Conjectures.Cuts.Cutb47801c22b54a3fa9402335a
    (h₁ : ∀ t : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ t → t ≤ (10 : ℝ) ^ (19 : ℕ) →
      (0 : ℝ) ≤ t - Chebyshev.theta t ∧ t - Chebyshev.theta t ≤ (2 : ℝ) * Real.sqrt t)
    (h₂ : ∀ t : ℝ, (10 : ℝ) ^ (19 : ℕ) ≤ t →
      |Chebyshev.theta t - t| ≤ ((1 : ℝ) / (1000000 : ℝ)) * t / Real.log t) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x hx12 _hx100
  let M0 : ℝ := Real.eulerMascheroniConstant +
    ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ))
  let S : ℝ → ℝ := fun u => ∑ p ∈ Finset.range (⌊u⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / (p : ℝ)
  have hxpos : (0 : ℝ) < x := lt_trans (by positivity) hx12
  have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx12.le
  -- Step 1: log 10 > 2, hence log(10^12) > 24 and log(10^19) > 38
  have hlog10 : (2 : ℝ) < Real.log (10 : ℝ) := by
    have he2 : Real.exp (2 : ℝ) < (10 : ℝ) := by
      have he3 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith only [he3, Real.exp_pos 1]
    have hlt := Real.log_lt_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at hlt
  have hlog12 : (24 : ℝ) < Real.log ((10 : ℝ) ^ (12 : ℕ)) := by
    rw [Real.log_pow]; norm_num; linarith only [hlog10]
  have hlog19 : (38 : ℝ) < Real.log ((10 : ℝ) ^ (19 : ℕ)) := by
    rw [Real.log_pow]; norm_num; linarith only [hlog10]
  have hlogx24 : (24 : ℝ) < Real.log x :=
    lt_trans hlog12 (Real.log_lt_log (by positivity) hx12)
  have hlogx_pos : (0 : ℝ) < Real.log x := lt_trans (by norm_num) hlogx24
  -- Step 2: Compare Finset.range ⌈x⌉₊ with Finset.range (⌊x⌋₊ + 1)
  have hceil_le : ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤ S x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨?_, hp.2⟩
      have hpx : (p : ℝ) < x := Nat.lt_ceil.mp hp.1
      have hpf : p ≤ ⌊x⌋₊ := (Nat.le_floor_iff hxpos.le).mpr hpx.le
      omega
    · intro p _ _
      positivity
  -- Step 3: GoldbachMertensSum.theta equals Chebyshev.theta
  have htheta_eq : ∀ t : ℝ, GoldbachMertensSum.theta t = Chebyshev.theta t := by
    intro t
    rfl
  -- Step 4: Difference identity for S(x) - log(log x) - (S(y) - log(log y))
  have hdiff_id : ∀ y : ℝ, x ≤ y →
      (S x - Real.log (Real.log x)) - (S y - Real.log (Real.log y)) =
        (Chebyshev.theta x - x) * GoldbachMertensSum.w x -
        (Chebyshev.theta y - y) * GoldbachMertensSum.w y +
        ∫ t in x..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t := by
    intro y hxy
    have hsplit : S y - S x = ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hfx : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
      have hunion : (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime =
          (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ∪ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime := by
        ext p
        by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
      have hdisj : Disjoint ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime)
          ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
        omega
      dsimp only [S]
      rw [hunion, Finset.sum_union hdisj]
      ring
    have hAbel := GoldbachMertensSum.abel_reciprocal_sum hx2 hxy
    have hBase := GoldbachMertensSmooth.baseline hx2 hxy
    have hThetaInt := GoldbachMertensSum.theta_mul_g_integrable hx2 hxy
    have hIdInt := GoldbachMertensSmooth.baseline_integrable hx2 hxy
    have hSubInt : (∫ t in x..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t) =
        (∫ t in x..y, t * GoldbachMertensSum.g t) -
        (∫ t in x..y, GoldbachMertensSum.theta t * GoldbachMertensSum.g t) := by
      have hcongr : ∫ t in x..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t =
          ∫ t in x..y, (t * GoldbachMertensSum.g t -
            GoldbachMertensSum.theta t * GoldbachMertensSum.g t) := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        rw [← htheta_eq t]
        ring
      rw [hcongr]
      exact intervalIntegral.integral_sub hIdInt hThetaInt
    have hw_eq : ∀ u : ℝ, GoldbachMertensSum.w u = 1 / (u * Real.log u) := fun _ => rfl
    have hg_eq : ∀ u : ℝ, GoldbachMertensSum.g u = (Real.log u + 1) / (u ^ 2 * (Real.log u) ^ 2) :=
      fun _ => rfl
    rw [hSubInt]
    have hBase' : y * GoldbachMertensSum.w y - x * GoldbachMertensSum.w x +
        (∫ t in x..y, t * GoldbachMertensSum.g t) =
        Real.log (Real.log y) - Real.log (Real.log x) := by
      simpa only [hw_eq, hg_eq] using hBase
    rw [← htheta_eq x, ← htheta_eq y]
    linarith only [hsplit, hAbel, hBase']
  -- Step 5: Tail integral bound on [A, B] for 10^19 <= A <= B
  have htail_int : ∀ A B : ℝ, (10 : ℝ) ^ (19 : ℕ) ≤ A → A ≤ B →
      ∫ t in A..B, (t - Chebyshev.theta t) * GoldbachMertensSum.g t ≤
        ((1 : ℝ) / (1000000 : ℝ)) * (1 / Real.log A + 1 / (2 * (Real.log A) ^ 2)) := by
    intro A B hA19 hAB
    have hA2 : (2 : ℝ) ≤ A := le_trans (by norm_num) hA19
    let f : ℝ → ℝ := fun t => ((1 : ℝ) / (1000000 : ℝ)) * ((Real.log t + 1) / (t * (Real.log t) ^ 3))
    let F : ℝ → ℝ := fun t => ((1 : ℝ) / (1000000 : ℝ)) * (-(1 / Real.log t) - 1 / (2 * (Real.log t) ^ 2))
    have hf_cont : ContinuousOn f (Set.Icc A B) := by
      intro t ht
      have ht2 : (2 : ℝ) ≤ t := le_trans hA2 ht.1
      have ht0 : t ≠ 0 := by linarith only [ht2]
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith only [ht2])).ne'
      have hden : t * (Real.log t) ^ 3 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 3 hlt0)
      unfold f
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hF_deriv : ∀ t ∈ Set.uIcc A B, HasDerivAt F (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      have ht2 : (2 : ℝ) ≤ t := le_trans hA2 ht.1
      have ht0 : t ≠ 0 := by linarith only [ht2]
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith only [ht2])).ne'
      have hlogd : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have hd1 : HasDerivAt (fun u => -(1 / Real.log u)) (1 / (t * (Real.log t) ^ 2)) t := by
        have h := ((hasDerivAt_const t (1 : ℝ)).div hlogd hlt0).neg
        convert h using 1
        field_simp [ht0, hlt0]
        ring
      have hd2 : HasDerivAt (fun u => 1 / (2 * (Real.log u) ^ 2))
          (-(1 / (t * (Real.log t) ^ 3))) t := by
        have hsq : HasDerivAt (fun u => 2 * (Real.log u) ^ 2) (4 * Real.log t * t⁻¹) t := by
          have h := (hlogd.pow 2).const_mul (2 : ℝ)
          convert h using 1
          ring
        have hden : 2 * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hlt0)
        have h := (hasDerivAt_const t (1 : ℝ)).div hsq hden
        convert h using 1
        field_simp [ht0, hlt0]
        ring
      have hd := (hd1.sub hd2).const_mul ((1 : ℝ) / (1000000 : ℝ))
      convert hd using 1
      dsimp only [f]
      field_simp [ht0, hlt0]
      ring
    have hLHS_int : IntervalIntegrable (fun t => (t - Chebyshev.theta t) * GoldbachMertensSum.g t)
        MeasureTheory.volume A B := by
      have h1 := GoldbachMertensSmooth.baseline_integrable hA2 hAB
      have h2 := GoldbachMertensSum.theta_mul_g_integrable hA2 hAB
      refine (h1.sub h2).congr fun t _ => ?_
      change t * GoldbachMertensSum.g t - GoldbachMertensSum.theta t * GoldbachMertensSum.g t =
        (t - Chebyshev.theta t) * GoldbachMertensSum.g t
      rw [htheta_eq t]
      ring
    have hRHS_int : IntervalIntegrable f MeasureTheory.volume A B :=
      hf_cont.intervalIntegrable_of_Icc hAB
    have hle_int : ∫ t in A..B, (t - Chebyshev.theta t) * GoldbachMertensSum.g t ≤
        ∫ t in A..B, f t := by
      apply intervalIntegral.integral_mono_on hAB hLHS_int hRHS_int
      intro t ht
      have ht19 : (10 : ℝ) ^ (19 : ℕ) ≤ t := le_trans hA19 ht.1
      have ht2 : (2 : ℝ) ≤ t := le_trans hA2 ht.1
      have htpos : (0 : ℝ) < t := by linarith only [ht2]
      have hltpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith only [ht2])
      have hbound : t - Chebyshev.theta t ≤ ((1 : ℝ) / (1000000 : ℝ)) * t / Real.log t := by
        have h := (abs_le.mp (h₂ t ht19)).1
        linarith only [h]
      have hg_nonneg : (0 : ℝ) ≤ GoldbachMertensSum.g t := by
        unfold GoldbachMertensSum.g; positivity
      calc
        (t - Chebyshev.theta t) * GoldbachMertensSum.g t
            ≤ (((1 : ℝ) / (1000000 : ℝ)) * t / Real.log t) * GoldbachMertensSum.g t :=
          mul_le_mul_of_nonneg_right hbound hg_nonneg
        _ = f t := by
          dsimp only [f, GoldbachMertensSum.g]
          field_simp [htpos.ne', hltpos.ne']
    have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hRHS_int
    have hB_pos : (0 : ℝ) < Real.log B := Real.log_pos (by linarith only [hA2, hAB])
    have hFB_nonpos : F B ≤ 0 := by
      dsimp only [F]
      have h1 : (0 : ℝ) ≤ 1 / Real.log B := by positivity
      have h2 : (0 : ℝ) ≤ 1 / (2 * (Real.log B) ^ 2) := by positivity
      nlinarith only [h1, h2]
    have hFA_eq : -F A = ((1 : ℝ) / (1000000 : ℝ)) * (1 / Real.log A + 1 / (2 * (Real.log A) ^ 2)) := by
      dsimp only [F]; ring
    calc
      ∫ t in A..B, (t - Chebyshev.theta t) * GoldbachMertensSum.g t
          ≤ ∫ t in A..B, f t := hle_int
      _ = F B - F A := hFT
      _ ≤ 0 - F A := sub_le_sub_right hFB_nonpos (F A)
      _ = ((1 : ℝ) / (1000000 : ℝ)) * (1 / Real.log A + 1 / (2 * (Real.log A) ^ 2)) := by
        rw [zero_sub]; exact hFA_eq
  -- Step 6: Uniform upper bound on (theta x - x) * w x + ∫_x^y (t - theta t) * g t for y >= max x (10^19)
  have hunif : ∀ y : ℝ, max x ((10 : ℝ) ^ (19 : ℕ)) ≤ y →
      (Chebyshev.theta x - x) * GoldbachMertensSum.w x +
        ∫ t in x..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t ≤
      6836e-9 / Real.log x := by
    intro y hy
    have hxy : x ≤ y := le_trans (le_max_left _ _) hy
    have h19y : (10 : ℝ) ^ (19 : ℕ) ≤ y := le_trans (le_max_right _ _) hy
    by_cases hx19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
    · -- Case 1: 10^12 < x <= 10^19
      have hwx_nonneg : (0 : ℝ) ≤ GoldbachMertensSum.w x := by
        unfold GoldbachMertensSum.w; positivity
      have hend : (Chebyshev.theta x - x) * GoldbachMertensSum.w x ≤ 0 := by
        have h0 : Chebyshev.theta x - x ≤ 0 := by
          have h1 := (h₁ x hx12.le hx19).1
          linarith only [h1]
        exact mul_nonpos_of_nonpos_of_nonneg h0 hwx_nonneg
      have hint_x_19 : IntervalIntegrable (fun t => (t - Chebyshev.theta t) * GoldbachMertensSum.g t)
          MeasureTheory.volume x ((10 : ℝ) ^ (19 : ℕ)) := by
        have h1 := GoldbachMertensSmooth.baseline_integrable hx2 hx19
        have h2 := GoldbachMertensSum.theta_mul_g_integrable hx2 hx19
        refine (h1.sub h2).congr fun t _ => ?_
        change t * GoldbachMertensSum.g t - GoldbachMertensSum.theta t * GoldbachMertensSum.g t = _
        rw [htheta_eq t]; ring
      have hint_19_y : IntervalIntegrable (fun t => (t - Chebyshev.theta t) * GoldbachMertensSum.g t)
          MeasureTheory.volume ((10 : ℝ) ^ (19 : ℕ)) y := by
        have h19_2 : (2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
        have h1 := GoldbachMertensSmooth.baseline_integrable h19_2 h19y
        have h2 := GoldbachMertensSum.theta_mul_g_integrable h19_2 h19y
        refine (h1.sub h2).congr fun t _ => ?_
        change t * GoldbachMertensSum.g t - GoldbachMertensSum.theta t * GoldbachMertensSum.g t = _
        rw [htheta_eq t]; ring
      have hsplit_int : ∫ t in x..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t =
          (∫ t in x..((10 : ℝ) ^ (19 : ℕ)), (t - Chebyshev.theta t) * GoldbachMertensSum.g t) +
          (∫ t in ((10 : ℝ) ^ (19 : ℕ))..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t) :=
        (intervalIntegral.integral_add_adjacent_intervals hint_x_19 hint_19_y).symm
      -- Bound middle integral [x, 10^19] using F1(t) = -2 / sqrt(t)
      have hmid_int : ∫ t in x..((10 : ℝ) ^ (19 : ℕ)),
            (t - Chebyshev.theta t) * GoldbachMertensSum.g t ≤
          (4 : ℝ) * (Real.log x + 1) / (Real.sqrt x * (Real.log x) ^ 2) := by
        let C : ℝ := 2 * (Real.log x + 1) / (Real.log x) ^ 2
        let f1 : ℝ → ℝ := fun t => C * (1 / (t * Real.sqrt t))
        let F1 : ℝ → ℝ := fun t => C * (-(2 / Real.sqrt t))
        have hf1_cont : ContinuousOn f1 (Set.Icc x ((10 : ℝ) ^ (19 : ℕ))) := by
          intro t ht
          have htpos : (0 : ℝ) < t := lt_of_lt_of_le hxpos ht.1
          have hsq0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
          have hden : t * Real.sqrt t ≠ 0 := mul_ne_zero htpos.ne' hsq0
          unfold f1
          exact ContinuousAt.continuousWithinAt (by fun_prop)
        have hF1_deriv : ∀ t ∈ Set.uIcc x ((10 : ℝ) ^ (19 : ℕ)), HasDerivAt F1 (f1 t) t := by
          intro t ht
          rw [Set.uIcc_of_le hx19] at ht
          have htpos : (0 : ℝ) < t := lt_of_lt_of_le hxpos ht.1
          have hsqpos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr htpos
          have hsqd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
            Real.hasDerivAt_sqrt htpos.ne'
          have hd : HasDerivAt (fun u => -(2 / Real.sqrt u)) (1 / (t * Real.sqrt t)) t := by
            have h := ((hasDerivAt_const t (2 : ℝ)).div hsqd hsqpos.ne').neg
            convert h using 1
            have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
            field_simp [htpos.ne', hsqpos.ne']
            nlinarith only [hsq2]
          exact hd.const_mul C
        have hRHS1_int : IntervalIntegrable f1 MeasureTheory.volume x ((10 : ℝ) ^ (19 : ℕ)) :=
          hf1_cont.intervalIntegrable_of_Icc hx19
        have hle1 : ∫ t in x..((10 : ℝ) ^ (19 : ℕ)),
              (t - Chebyshev.theta t) * GoldbachMertensSum.g t ≤
            ∫ t in x..((10 : ℝ) ^ (19 : ℕ)), f1 t := by
          apply intervalIntegral.integral_mono_on hx19 hint_x_19 hRHS1_int
          intro t ht
          have ht12 : (10 : ℝ) ^ (12 : ℕ) ≤ t := le_trans hx12.le ht.1
          have htpos : (0 : ℝ) < t := lt_of_lt_of_le hxpos ht.1
          have hsqpos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr htpos
          have hlt_ge : Real.log x ≤ Real.log t := Real.log_le_log hxpos ht.1
          have hltpos : (0 : ℝ) < Real.log t := lt_of_lt_of_le hlogx_pos hlt_ge
          have hlog_ratio : (Real.log t + 1) / (Real.log t) ^ 2 ≤
              (Real.log x + 1) / (Real.log x) ^ 2 := by
            have h1 : (Real.log t + 1) / (Real.log t) ^ 2 =
                1 / Real.log t + 1 / (Real.log t) ^ 2 := by field_simp [hltpos.ne']
            have h2 : (Real.log x + 1) / (Real.log x) ^ 2 =
                1 / Real.log x + 1 / (Real.log x) ^ 2 := by field_simp [hlogx_pos.ne']
            rw [h1, h2]
            have hi1 : 1 / Real.log t ≤ 1 / Real.log x := one_div_le_one_div_of_le hlogx_pos hlt_ge
            have hi2 : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log x) ^ 2 :=
              one_div_le_one_div_of_le (pow_pos hlogx_pos 2)
                (pow_le_pow_left₀ hlogx_pos.le hlt_ge 2)
            linarith only [hi1, hi2]
          have hg_nonneg : (0 : ℝ) ≤ GoldbachMertensSum.g t := by
            unfold GoldbachMertensSum.g; positivity
          have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
          calc
            (t - Chebyshev.theta t) * GoldbachMertensSum.g t
                ≤ (2 * Real.sqrt t) * GoldbachMertensSum.g t :=
              mul_le_mul_of_nonneg_right (h₁ t ht12 ht.2).2 hg_nonneg
            _ = (2 / (t * Real.sqrt t)) * ((Real.log t + 1) / (Real.log t) ^ 2) := by
              unfold GoldbachMertensSum.g
              field_simp [htpos.ne', hsqpos.ne', hltpos.ne']
              nlinarith only [hsq2]
            _ ≤ (2 / (t * Real.sqrt t)) * ((Real.log x + 1) / (Real.log x) ^ 2) :=
              mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
            _ = f1 t := by
              dsimp only [f1, C]; ring
        have hFT1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF1_deriv hRHS1_int
        have hC_nonneg : (0 : ℝ) ≤ C := by dsimp only [C]; positivity
        have hF1_top : F1 ((10 : ℝ) ^ (19 : ℕ)) ≤ 0 := by
          dsimp only [F1]
          have h2pos : (0 : ℝ) ≤ 2 / Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) := by positivity
          nlinarith only [hC_nonneg, h2pos]
        have hF1_bot : -F1 x = (4 : ℝ) * (Real.log x + 1) / (Real.sqrt x * (Real.log x) ^ 2) := by
          dsimp only [F1, C]; ring
        calc
          ∫ t in x..((10 : ℝ) ^ (19 : ℕ)), (t - Chebyshev.theta t) * GoldbachMertensSum.g t
              ≤ ∫ t in x..((10 : ℝ) ^ (19 : ℕ)), f1 t := hle1
          _ = F1 ((10 : ℝ) ^ (19 : ℕ)) - F1 x := hFT1
          _ ≤ 0 - F1 x := sub_le_sub_right hF1_top (F1 x)
          _ = (4 : ℝ) * (Real.log x + 1) / (Real.sqrt x * (Real.log x) ^ 2) := by
            rw [zero_sub]; exact hF1_bot
      have htail19 := htail_int ((10 : ℝ) ^ (19 : ℕ)) y le_rfl h19y
      -- Numeric combination in Case 1
      have hsqx : (1000000 : ℝ) < Real.sqrt x := by
        have h12 : ((1000000 : ℝ)) ^ 2 = (10 : ℝ) ^ (12 : ℕ) := by norm_num
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1000000 : ℝ)), h12]
        exact Real.sqrt_lt_sqrt (by positivity) hx12
      have hmid_num : (4 : ℝ) * (Real.log x + 1) / (Real.sqrt x * (Real.log x) ^ 2) ≤
          (42e-7 : ℝ) / Real.log x := by
        rw [div_le_div_iff₀ (by positivity) hlogx_pos]
        have hsqx' : (1000000 : ℝ) ≤ Real.sqrt x := hsqx.le
        have h1 : (4 : ℝ) * (Real.log x + 1) ≤ (42 / 10 : ℝ) * Real.log x := by
          linarith only [hlogx24]
        have h2 : (4 : ℝ) * (Real.log x + 1) * Real.log x ≤
            (42 / 10 : ℝ) * (Real.log x) ^ 2 := by
          nlinarith only [h1, hlogx_pos]
        have h3 : (42 / 10 : ℝ) * (Real.log x) ^ 2 =
            (42e-7 : ℝ) * (1000000 : ℝ) * (Real.log x) ^ 2 := by norm_num
        have h4 : (42e-7 : ℝ) * (1000000 : ℝ) * (Real.log x) ^ 2 ≤
            (42e-7 : ℝ) * (Real.sqrt x * (Real.log x) ^ 2) := by
          have hnn : (0 : ℝ) ≤ (42e-7 : ℝ) * (Real.log x) ^ 2 := by positivity
          nlinarith only [hsqx', hnn]
        linarith only [h2, h3, h4]
      have htail_num : ((1 : ℝ) / (1000000 : ℝ)) *
            (1 / Real.log ((10 : ℝ) ^ (19 : ℕ)) + 1 / (2 * (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 2)) ≤
          (11e-7 : ℝ) / Real.log x := by
        have hlogx_le19 : Real.log x ≤ Real.log ((10 : ℝ) ^ (19 : ℕ)) :=
          Real.log_le_log hxpos hx19
        have h1 : 1 / Real.log ((10 : ℝ) ^ (19 : ℕ)) ≤ 1 / Real.log x :=
          one_div_le_one_div_of_le hlogx_pos hlogx_le19
        have h2 : 1 / (2 * (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 2) ≤ (1 / (76 : ℝ)) * (1 / Real.log x) := by
          have ha : (76 : ℝ) * Real.log x ≤ 2 * (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 2 := by
            nlinarith only [hlog19, hlogx_le19, hlogx_pos]
          have hb : 1 / (2 * (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 2) ≤ 1 / ((76 : ℝ) * Real.log x) :=
            one_div_le_one_div_of_le (by positivity) ha
          have hc : (1 : ℝ) / ((76 : ℝ) * Real.log x) = (1 / (76 : ℝ)) * (1 / Real.log x) := by ring
          linarith only [hb, hc]
        have h3 : (1 / Real.log x) + (1 / (76 : ℝ)) * (1 / Real.log x) ≤ (11 / 10 : ℝ) / Real.log x := by
          have hinv : (0 : ℝ) < 1 / Real.log x := by positivity
          have heq : (11 / 10 : ℝ) / Real.log x = (11 / 10 : ℝ) * (1 / Real.log x) := by ring
          rw [heq]; linarith only [hinv]
        have heq2 : (11e-7 : ℝ) / Real.log x = ((1 : ℝ) / (1000000 : ℝ)) * ((11 / 10 : ℝ) / Real.log x) := by
          ring
        rw [heq2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith only [h1, h2, h3]
      have hsum_num : (42e-7 : ℝ) / Real.log x + (11e-7 : ℝ) / Real.log x ≤ 6836e-9 / Real.log x := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hlogx_pos.le
      calc
        (Chebyshev.theta x - x) * GoldbachMertensSum.w x +
            ∫ t in x..y, (t - Chebyshev.theta t) * GoldbachMertensSum.g t
            ≤ 0 + ((4 : ℝ) * (Real.log x + 1) / (Real.sqrt x * (Real.log x) ^ 2) +
                ((1 : ℝ) / (1000000 : ℝ)) *
                  (1 / Real.log ((10 : ℝ) ^ (19 : ℕ)) +
                    1 / (2 * (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 2))) := by
              rw [hsplit_int]
              exact add_le_add hend (add_le_add hmid_int htail19)
        _ ≤ (42e-7 : ℝ) / Real.log x + (11e-7 : ℝ) / Real.log x := by
              rw [zero_add]
              exact add_le_add hmid_num htail_num
        _ ≤ 6836e-9 / Real.log x := hsum_num
    · -- Case 2: 10^19 < x <= exp 100
      have hx19_lt : (10 : ℝ) ^ (19 : ℕ) < x := lt_of_not_ge hx19
      have hlogx38 : (38 : ℝ) < Real.log x :=
        lt_trans hlog19 (Real.log_lt_log (by positivity) hx19_lt)
      have hend : (Chebyshev.theta x - x) * GoldbachMertensSum.w x ≤
          ((1 : ℝ) / (1000000 : ℝ)) / (Real.log x) ^ 2 := by
        have hwx_nonneg : (0 : ℝ) ≤ GoldbachMertensSum.w x := by
          unfold GoldbachMertensSum.w; positivity
        have hbound : Chebyshev.theta x - x ≤ ((1 : ℝ) / (1000000 : ℝ)) * x / Real.log x :=
          (abs_le.mp (h₂ x hx19_lt.le)).2
        calc
          (Chebyshev.theta x - x) * GoldbachMertensSum.w x
              ≤ (((1 : ℝ) / (1000000 : ℝ)) * x / Real.log x) * GoldbachMertensSum.w x :=
            mul_le_mul_of_nonneg_right hbound hwx_nonneg
          _ = ((1 : ℝ) / (1000000 : ℝ)) / (Real.log x) ^ 2 := by
            unfold GoldbachMertensSum.w
            field_simp [hxpos.ne', hlogx_pos.ne']
      have htailx := htail_int x y hx19_lt.le hxy
      have hcomb : ((1 : ℝ) / (1000000 : ℝ)) / (Real.log x) ^ 2 +
            ((1 : ℝ) / (1000000 : ℝ)) * (1 / Real.log x + 1 / (2 * (Real.log x) ^ 2)) ≤
          6836e-9 / Real.log x := by
        have hsq_le : 1 / (Real.log x) ^ 2 ≤ (1 / (38 : ℝ)) * (1 / Real.log x) := by
          have ha : (38 : ℝ) * Real.log x ≤ (Real.log x) ^ 2 := by
            nlinarith only [hlogx38, hlogx_pos]
          have hb : 1 / (Real.log x) ^ 2 ≤ 1 / ((38 : ℝ) * Real.log x) :=
            one_div_le_one_div_of_le (by positivity) ha
          have hc : (1 : ℝ) / ((38 : ℝ) * Real.log x) = (1 / (38 : ℝ)) * (1 / Real.log x) := by ring
          linarith only [hb, hc]
        have h2sq : 1 / (2 * (Real.log x) ^ 2) = (1 / (2 : ℝ)) * (1 / (Real.log x) ^ 2) := by ring
        have hinv_pos : (0 : ℝ) < 1 / Real.log x := by positivity
        have heq1 : ((1 : ℝ) / (1000000 : ℝ)) / (Real.log x) ^ 2 =
            ((1 : ℝ) / (1000000 : ℝ)) * (1 / (Real.log x) ^ 2) := by ring
        have heq2 : 6836e-9 / Real.log x = 6836e-9 * (1 / Real.log x) := by ring
        rw [h2sq, heq1, heq2]
        nlinarith only [hsq_le, hinv_pos]
      linarith only [hend, htailx, hcomb]
  -- Step 7: Pass to the limit y -> atTop using Task5ec7200ff0d3a3308cbcb1f7
  have hlim_S : Filter.Tendsto (fun y : ℝ => S y - Real.log (Real.log y))
      Filter.atTop (nhds M0) := Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
  have hlim_lhs : Filter.Tendsto
      (fun y : ℝ => (S x - Real.log (Real.log x)) - (S y - Real.log (Real.log y)))
      Filter.atTop (nhds ((S x - Real.log (Real.log x)) - M0)) :=
    tendsto_const_nhds.sub hlim_S
  have hlim_err : Filter.Tendsto
      (fun y : ℝ => 6836e-9 / Real.log x + ((1 : ℝ) / (1000000 : ℝ)) / (Real.log y) ^ 2)
      Filter.atTop (nhds (6836e-9 / Real.log x + 0)) := by
    apply tendsto_const_nhds.add
    have hlog2 : Filter.Tendsto (fun y : ℝ => (Real.log y) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop
    have hinv : Filter.Tendsto (fun y : ℝ => ((Real.log y) ^ 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hlog2
    have hmul : Filter.Tendsto (fun y : ℝ => ((1 : ℝ) / (1000000 : ℝ)) * ((Real.log y) ^ 2)⁻¹)
        Filter.atTop (nhds (((1 : ℝ) / (1000000 : ℝ)) * 0)) := hinv.const_mul _
    simpa only [div_eq_mul_inv, mul_zero] using hmul
  have hev : ∀ᶠ y : ℝ in Filter.atTop,
      (S x - Real.log (Real.log x)) - (S y - Real.log (Real.log y)) ≤
        6836e-9 / Real.log x + ((1 : ℝ) / (1000000 : ℝ)) / (Real.log y) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max x ((10 : ℝ) ^ (19 : ℕ)))] with y hy
    have hxy : x ≤ y := le_trans (le_max_left _ _) hy
    have h19y : (10 : ℝ) ^ (19 : ℕ) ≤ y := le_trans (le_max_right _ _) hy
    have hypos : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) h19y
    have hlogy_pos : (0 : ℝ) < Real.log y := Real.log_pos (lt_of_lt_of_le (by norm_num) h19y)
    have hwy_nonneg : (0 : ℝ) ≤ GoldbachMertensSum.w y := by
      unfold GoldbachMertensSum.w; positivity
    have hyend : -((Chebyshev.theta y - y) * GoldbachMertensSum.w y) ≤
        ((1 : ℝ) / (1000000 : ℝ)) / (Real.log y) ^ 2 := by
      have hbound : -(Chebyshev.theta y - y) ≤ ((1 : ℝ) / (1000000 : ℝ)) * y / Real.log y := by
        have h := (abs_le.mp (h₂ y h19y)).1
        linarith only [h]
      calc
        -((Chebyshev.theta y - y) * GoldbachMertensSum.w y)
            = (-(Chebyshev.theta y - y)) * GoldbachMertensSum.w y := by ring
        _ ≤ (((1 : ℝ) / (1000000 : ℝ)) * y / Real.log y) * GoldbachMertensSum.w y :=
          mul_le_mul_of_nonneg_right hbound hwy_nonneg
        _ = ((1 : ℝ) / (1000000 : ℝ)) / (Real.log y) ^ 2 := by
          unfold GoldbachMertensSum.w
          field_simp [hypos.ne', hlogy_pos.ne']
    have hid := hdiff_id y hxy
    have hu := hunif y hy
    linarith only [hid, hu, hyend]
  have hfinal : (S x - Real.log (Real.log x)) - M0 ≤ 6836e-9 / Real.log x + 0 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_err hev
  change ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / (p : ℝ) ≤
    Real.log (Real.log x) + M0 + 6836e-9 / Real.log x
  linarith only [hceil_le, hfinal]
