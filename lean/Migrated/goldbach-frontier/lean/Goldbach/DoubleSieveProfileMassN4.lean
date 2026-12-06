import Goldbach.DoubleSieveProfileMassPoint

/-! # Double sieve · A1: the four-fold integrals of the window bound

`inner B - inner A ≤ (B - A) · Q` on the box (`window_le_Q`); `Q` is `Good4`; the integrals of the
three parts of `Q` (`N4_mainF_le`, `N4_thinOut_le`, `N4_thinIn_le`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

lemma window_le_Q {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X)) {A B : ℝ} (hA : 0 < A)
    (hAB : A ≤ B) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : t₁ ∈ Icc (zR X) (x X)) (h₂ : t₂ ∈ Icc (zR X) (x X))
    (h₃ : t₃ ∈ Icc (zR X) (x X)) (h₄ : t₄ ∈ Icc (zR X) (x X)) :
    inner τ X B t₁ t₂ t₃ t₄ - inner τ X A t₁ t₂ t₃ t₄ ≤ (B - A) *
      (mainF τ X A B t₁ t₂ t₃ t₄ + thinOut X t₁ t₂ t₃ t₄ + thinIn X A B t₁ t₂ t₃ t₄) := by
  have hT := T_pos hZ h₁.1 h₂.1 h₃.1 h₄.1
  set T := t₁ * t₂ * t₃ * t₄ with hTdef
  set Q := mainF τ X A B t₁ t₂ t₃ t₄ + thinOut X t₁ t₂ t₃ t₄ + thinIn X A B t₁ t₂ t₃ t₄
  have hAT : A / T ≤ B / T := div_le_div_of_nonneg_right hAB hT.le
  rw [inner_eq τ hZ hZx (by linarith) h₁.1 h₂.1 h₃.1 h₄.1,
    inner_eq τ hZ hZx hA.le h₁.1 h₂.1 h₃.1 h₄.1,
    intervalIntegral.integral_interval_sub_left
      (G_ii τ hτ hZ h₁.1 h₂.1 h₃.1 h₄.1 (div_nonneg (by linarith) hT.le))
      (G_ii τ hτ hZ h₁.1 h₂.1 h₃.1 h₄.1 (div_nonneg hA.le hT.le))]
  calc ∫ u in A / T..B / T, G τ X t₁ t₂ t₃ t₄ u ≤ ∫ u in A / T..B / T, T * Q :=
        intervalIntegral.integral_mono_on hAT (G_ii τ hτ hZ h₁.1 h₂.1 h₃.1 h₄.1 hAT)
          intervalIntegrable_const fun u hu =>
            G_le_Q hτ hx hZ hZx hlog hA hAB h₁ h₂ h₃ h₄ hu.1 hu.2
    _ = (B - A) * Q := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp

lemma Good4.const_mul {A B r : ℝ} {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Good4 A B f) :
    Good4 A B (fun a b c d => r * f a b c d) := by
  obtain ⟨hm, M, hM⟩ := hf
  exact ⟨measurable_const.mul hm, |r| * M, fun a ha b hb c hc d hd => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM a ha b hb c hc d hd) (abs_nonneg r)⟩

lemma N4_const_mul (A B r : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    N4 A B (fun a b c d => r * f a b c d) = r * N4 A B f := by
  simp only [N4, intervalIntegral.integral_const_mul]

lemma N4_prod4 (A B : ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    N4 A B (fun a b c d => f₁ a * f₂ b * f₃ c * f₄ d) =
      (∫ t in A..B, f₁ t) * (∫ t in A..B, f₂ t) * (∫ t in A..B, f₃ t) * (∫ t in A..B, f₄ t) := by
  simp only [N4, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

lemma good4_mainF (τ : DSTable) {X : ℕ} (hZ : 2 ≤ zR X) (A B : ℝ) :
    Good4 (zR X) (x X) (mainF τ X A B) := by
  unfold mainF
  exact Good4.sum S5 fun c _ => Good4.const_mul (((good4_lamF hZ _ _ _ _ _ _).add
    (good4_lamF hZ _ _ _ _ _ _)).add (good4_lamF hZ _ _ _ _ _ _))

lemma good4_thinIn {X : ℕ} (hZ : 2 ≤ zR X) (A B : ℝ) : Good4 (zR X) (x X) (thinIn X A B) := by
  unfold thinIn
  exact Good4.const_mul (Good4.sum _ fun c' _ => Good4.sum _ fun d _ => good4_lamF hZ _ _ _ _ _ _)

lemma good4_th_div {X : ℕ} (hZ : 2 ≤ zR X) (i : Fin 4) :
    Good4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] i) / (a * b * c * d)) := by
  refine ⟨?_, 1, fun a ha b hb c hc d hd => ?_⟩
  · have m1 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.1) := measurable_fst.fst.fst
    have m2 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.2) := measurable_fst.fst.snd
    have m3 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.2) := measurable_fst.snd
    have m4 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.2) := measurable_snd
    refine Measurable.div ?_ (((m1.mul m2).mul m3).mul m4)
    fin_cases i
    · exact (measurable_th X).comp m1
    · exact (measurable_th X).comp m2
    · exact (measurable_th X).comp m3
    · exact (measurable_th X).comp m4
  · have h1 : 1 ≤ a * b * c * d := by
      have : (1 : ℝ) ≤ a := by linarith [ha.1]
      have : (1 : ℝ) ≤ b := by linarith [hb.1]
      have : (1 : ℝ) ≤ c := by linarith [hc.1]
      have : (1 : ℝ) ≤ d := by linarith [hd.1]
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have t0 := th_nonneg X (![a, b, c, d] i)
    have t1 := th_le_one X (![a, b, c, d] i)
    rw [abs_of_nonneg (div_nonneg t0 (by linarith)), div_le_one (by linarith)]
    linarith

lemma good4_thinOut {X : ℕ} (hZ : 2 ≤ zR X) : Good4 (zR X) (x X) (thinOut X) := by
  unfold thinOut
  exact Good4.const_mul ((((good4_th_div hZ 0).add (good4_th_div hZ 1)).add
    (good4_th_div hZ 2)).add (good4_th_div hZ 3))

/-- Integral of `1/t` over `[Z, x]`. -/
lemma int_inv_le {X : ℕ} (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) :
    ∫ t in zR X..x X, t⁻¹ ≤ Real.log (x X) := by
  rw [integral_inv_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ zR X by linarith)]

lemma th_le_sum {X : ℕ} (hx : 1 < x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X))
    (hZ : 2 ≤ zR X) {t : ℝ} (ht : zR X ≤ t) (htx : t ≤ x X) :
    th X t ≤ ∑ c ∈ Finset.Icc 40 300,
      (Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t := by
  by_cases hth : dsThin X t
  · have hc := cell_mem_Icc hx hlog hZ ht htx
    have hmem : t ∈ Ico (cB X (dsCellX X t) / 4) (cB X (dsCellX X t)) := by
      have h1 := (cell_mem hx (by linarith) rfl).2
      have h2 : cB X (dsCellX X t) ≤ 4 * t := by
        unfold dsThin at hth; rw [cB_eq_rpow X _ (by linarith)]; exact hth
      exact ⟨by linarith, h1⟩
    calc th X t = (Ico (cB X (dsCellX X t) / 4) (cB X (dsCellX X t))).indicator
          (fun _ => (1 : ℝ)) t := by unfold th; rw [if_pos hth, indicator_of_mem hmem]
      _ ≤ _ := single_le_sum (f := fun c => (Ico (cB X c / 4) (cB X c)).indicator
          (fun _ => (1 : ℝ)) t) (fun c _ => indicator_nonneg (fun _ _ => zero_le_one) _) hc
  · have : th X t = 0 := by unfold th; rw [if_neg hth]
    rw [this]
    exact sum_nonneg fun c _ => indicator_nonneg (fun _ _ => zero_le_one) _

lemma int_band_le {X : ℕ} (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) (c : ℕ) :
    ∫ t in zR X..x X, (Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t * t⁻¹ ≤
      Real.log 4 := by
  have hp : 0 < cB X c := Real.exp_pos _
  have hgi : IntegrableOn (fun t : ℝ => t⁻¹) (Icc (cB X c / 4) (cB X c)) := by
    refine (continuousOn_inv₀.mono fun t ht => ?_).integrableOn_Icc
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith [ht.1]
  calc ∫ t in zR X..x X, (Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t * t⁻¹
      = ∫ t in Ioc (zR X) (x X) ∩ Ico (cB X c / 4) (cB X c), t⁻¹ := by
        rw [intervalIntegral.integral_of_le hZx, ← setIntegral_indicator measurableSet_Ico]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        by_cases h : t ∈ Ico (cB X c / 4) (cB X c)
        · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
        · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    _ ≤ ∫ t in Icc (cB X c / 4) (cB X c), t⁻¹ := by
        refine setIntegral_mono_set hgi ?_ ?_
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall fun t ht =>
            inv_nonneg.mpr ((div_pos hp (by norm_num)).le.trans ht.1)
        · exact Filter.Eventually.of_forall fun t ht => ⟨ht.2.1, ht.2.2.le⟩
    _ = Real.log 4 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          integral_inv_of_pos (by positivity) hp]
        congr 1
        field_simp

lemma int_th_le {X : ℕ} (hx : 1 < x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X))
    (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) :
    ∫ t in zR X..x X, th X t / t ≤ 261 * Real.log 4 := by
  have hii : ∀ c ∈ Finset.Icc 40 300, IntervalIntegrable
      (fun t => (Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t * t⁻¹) volume
      (zR X) (x X) := fun c _ =>
    ii_of_bdd (M := 1) ((measurable_const.indicator measurableSet_Ico).mul measurable_inv) hZx
      fun t ht => by
        have ht1 : 1 ≤ t := by linarith [ht.1]
        rw [abs_mul, abs_inv, abs_of_pos (show (0 : ℝ) < t by linarith)]
        have : |(Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t| ≤ 1 := by
          by_cases h : t ∈ Ico (cB X c / 4) (cB X c)
          · rw [indicator_of_mem h]; norm_num
          · rw [indicator_of_notMem h]; norm_num
        have h2 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
        have h3 : 0 ≤ t⁻¹ := by positivity
        have := mul_le_mul this h2 h3 (by norm_num)
        linarith
  have hthi : IntervalIntegrable (fun t => th X t / t) volume (zR X) (x X) :=
    ii_of_bdd (M := 1) ((measurable_th X).div measurable_id) hZx fun t ht => by
      have ht1 : 1 ≤ t := by linarith [ht.1]
      rw [abs_of_nonneg (div_nonneg (th_nonneg X t) (by linarith)), div_le_one (by linarith)]
      linarith [th_le_one X t]
  calc ∫ t in zR X..x X, th X t / t ≤ ∫ t in zR X..x X, ∑ c ∈ Finset.Icc 40 300,
        (Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t * t⁻¹ := by
        refine intervalIntegral.integral_mono_on hZx hthi
          (IntervalIntegrable.sum (Finset.Icc 40 300) hii |>.congr (fun t _ => by
            simp only [Finset.sum_apply])) fun t ht => ?_
        rw [div_eq_mul_inv, ← sum_mul]
        exact mul_le_mul_of_nonneg_right (th_le_sum hx hlog hZ ht.1 ht.2)
          (inv_nonneg.mpr (by linarith [ht.1]))
    _ = ∑ c ∈ Finset.Icc 40 300, ∫ t in zR X..x X,
          (Ico (cB X c / 4) (cB X c)).indicator (fun _ => (1 : ℝ)) t * t⁻¹ :=
        intervalIntegral.integral_finsetSum hii
    _ ≤ ∑ _c ∈ Finset.Icc 40 300, Real.log 4 := sum_le_sum fun c _ => int_band_le hZ hZx c
    _ = 261 * Real.log 4 := by simp

end DsA1

end

end Goldbach
