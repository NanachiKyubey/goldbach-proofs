import Goldbach.LinnikDefs

/-! Period-one integration and the central mass of the finite Fejér kernel. -/

namespace Goldbach.Linnik.Windows

open Finset MeasureTheory
open scoped Classical

noncomputable section

theorem haarProbability : IsProbabilityMeasure haar :=
  ⟨by simp [haar, circle, Real.volume_Ico]⟩

local instance : IsProbabilityMeasure haar := haarProbability

theorem haar₂Probability : IsProbabilityMeasure haar₂ := by
  change IsProbabilityMeasure (haar.prod haar)
  infer_instance

abbrev centeredHaar : Measure ℝ := volume.restrict (Set.Ico (-(1 / 2 : ℝ)) (1 / 2))

abbrev centeredHaar₂ : Measure (ℝ × ℝ) := centeredHaar.prod centeredHaar

private lemma integral_Ico_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Set.Ico a b, f z) = ∫ z in a..b, f z := by
  rw [intervalIntegral.integral_of_le hab, integral_Ico_eq_integral_Ioc]

private lemma integral_haar_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (y : ℝ) :
    (∫ t, f (y - t) ∂haar) = ∫ t, f t ∂haar := by
  rw [haar, circle, integral_Ico_interval _ zero_le_one,
    integral_Ico_interval _ zero_le_one, intervalIntegral.integral_comp_sub_left]
  simpa using hf.intervalIntegral_add_eq (y - 1) 0

private lemma integral_haar_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) :
    (∫ t, f t ∂haar) = ∫ t, f t ∂centeredHaar := by
  change (∫ t in Set.Ico (0 : ℝ) 1, f t) = ∫ t in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), f t
  rw [integral_Ico_interval _ zero_le_one, integral_Ico_interval _ (by norm_num)]
  convert hf.intervalIntegral_add_eq 0 (-(1 / 2 : ℝ)) using 2 <;> norm_num

theorem integral_haar₂_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E} (y : ℝ × ℝ)
    (h₁ : ∀ z, Function.Periodic (fun t => f (t, z)) 1)
    (h₂ : ∀ z, Function.Periodic (fun t => f (z, t)) 1)
    (hf : Integrable f haar₂)
    (hg : Integrable (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) haar₂) :
    (∫ t, f (y.1 - t.1, y.2 - t.2) ∂haar₂) = ∫ t, f t ∂haar₂ := by
  rw [haar₂, integral_prod _ hg, integral_prod _ hf]
  simp_rw [integral_haar_reflect (h₂ _) y.2]
  apply integral_haar_reflect (f := fun x => ∫ z, f (x, z) ∂haar) _ y.1
  intro t
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => h₁ z t)

theorem integral_haar₂_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E}
    (h₁ : ∀ z, Function.Periodic (fun t => f (t, z)) 1)
    (h₂ : ∀ z, Function.Periodic (fun t => f (z, t)) 1)
    (hf : Integrable f haar₂) (hg : Integrable f centeredHaar₂) :
    (∫ t, f t ∂haar₂) = ∫ t, f t ∂centeredHaar₂ := by
  rw [haar₂, integral_prod _ hf, integral_prod _ hg]
  simp_rw [integral_haar_center (h₂ _)]
  apply integral_haar_center
  intro t
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => h₁ z t)

theorem integrable_bounded {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf (Filter.Eventually.of_forall hC)

theorem continuous_e : Continuous e := by
  unfold e
  fun_prop

theorem e_int (k : ℤ) : e (k : ℝ) = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨k, rfl⟩

theorem e_zero : e 0 = 1 := by simpa using e_int 0

theorem e_int_mul_periodic (k : ℤ) : Function.Periodic (fun t : ℝ => e ((k : ℝ) * t)) 1 := by
  intro t
  change e ((k : ℝ) * (t + 1)) = e ((k : ℝ) * t)
  rw [mul_add, mul_one, Fourier.e_add, e_int, mul_one]

theorem integral_e_haar (k : ℤ) :
    (∫ t, e ((k : ℝ) * t) ∂haar) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, e_zero, integral_const]
  rw [if_neg hk, haar, circle, integral_Ico_interval _ zero_le_one]
  let c : ℂ := 2 * Real.pi * (k : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hk') Complex.I_ne_zero
  have hphase (t : ℝ) : e ((k : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold e c
    push_cast
    ring_nf
  simp only [hphase, integral_exp_mul_complex hc]
  rw [← hphase 1, ← hphase 0]
  simp [e_int, e_zero]

theorem band_zero (m : ℕ) : (0 : ℤ) ∈ band m := by
  have hp : 0 < (2 : ℤ)^m := by positivity
  exact mem_Ioo.mpr ⟨neg_lt_zero.mpr hp, hp⟩

theorem fejer_fourier (m : ℕ) (t : ℝ) :
    (fejerKernel (2^m) t : ℂ) =
      ∑ k ∈ band m, (fejerW (2^m) k : ℂ) * e ((k : ℝ) * t) := by
  let a (k : ℤ) : ℂ := (fejerW (2^m) k : ℂ) * e ((k : ℝ) * t)
  let S := Icc (-((2 : ℤ)^m)) ((2 : ℤ)^m)
  have ha (k : ℤ) : (starRingEnd ℂ) (a k) = a (-k) := by
    simp [a, fejerW, Fourier.conj_e, neg_mul]
  have hreal : (starRingEnd ℂ) (∑ k ∈ S, a k) = ∑ k ∈ S, a k := by
    simp only [map_sum, ha]
    exact sum_nbij' (fun k => -k) (fun k => -k)
      (fun k hk => by simp only [S, mem_Icc] at hk ⊢; omega)
      (fun k hk => by simp only [S, mem_Icc] at hk ⊢; omega)
      (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun _ _ => rfl)
  have hre : (∑ k ∈ S, a k).re = fejerKernel (2^m) t := by
    simp [S, a, fejerKernel, Complex.re_sum, Complex.mul_re]
  rw [← hre, Complex.conj_eq_iff_re.mp hreal]
  change (∑ k ∈ S, a k) = ∑ k ∈ band m, a k
  symm
  refine sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
  · rw [band, mem_Ioo] at hk
    exact mem_Icc.mpr ⟨hk.1.le, hk.2.le⟩
  · simp only [band, S, mem_Icc, mem_Ioo] at hk hnot
    have h : k = -((2 : ℤ)^m) ∨ k = (2 : ℤ)^m := by omega
    have hp : (2 : ℝ)^m ≠ 0 := by positivity
    rcases h with rfl | rfl <;> simp [a, fejerW, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m), hp]

theorem continuous_fejer (K : ℕ) : Continuous (fejerKernel K) := by
  unfold fejerKernel
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (Complex.continuous_re.comp (continuous_e.comp (continuous_const.mul continuous_id)))

theorem fejer_periodic (K : ℕ) : Function.Periodic (fejerKernel K) 1 := by
  intro t
  unfold fejerKernel
  exact sum_congr rfl fun k _ => by
    have h : e ((k : ℝ) * (t + 1)) = e ((k : ℝ) * t) := e_int_mul_periodic k t
    rw [h]

theorem fejer_le (K : ℕ) (hK : 0 < K) (t : ℝ) : fejerKernel K t ≤ (K : ℝ) := by
  rw [fejerKernel_eq_norm_sq_div K hK]
  have hnorm : ‖∑ n ∈ range K, e ((n : ℝ) * t)‖ ≤ (K : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Exc.norm_e])
  rw [div_le_iff₀ (Nat.cast_pos.mpr hK)]
  simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

theorem integral_fejer_haar (m : ℕ) : (∫ t, fejerKernel (2^m) t ∂haar) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [fejer_fourier]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_e_haar]
    rw [sum_eq_single_of_mem 0 (band_zero m)]
    · simp [fejerW]
    · intro k _ hk
      simp [hk]
  · intro k _
    have hc : Continuous (fun t : ℝ => (fejerW (2^m) k : ℂ) * e ((k : ℝ) * t)) :=
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
    apply integrable_bounded hc.aestronglyMeasurable (C := ‖(fejerW (2^m) k : ℂ)‖)
    intro t
    simp [Exc.norm_e]

private lemma norm_e_sub_one (t : ℝ) : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have he : e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, Real.norm_eq_abs, abs_mul, abs_two]

theorem norm_e_sub_le (u v : ℝ) : ‖e u - e v‖ ≤ 2 * Real.pi * |u - v| := by
  have hdiff : e u - e v = (e (u - v) - 1) * e v := by
    rw [sub_mul, ← Fourier.e_add, sub_add_cancel, one_mul]
  rw [hdiff, norm_mul, Exc.norm_e, mul_one, norm_e_sub_one]
  have h := Real.abs_sin_le_abs (x := Real.pi * (u - v))
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

def centralInterval (K : ℕ) : Set ℝ := Set.Ico (-(1 / (2 * (K : ℝ)))) (1 / (2 * (K : ℝ)))

theorem centralInterval_subset (K : ℕ) (hK : 0 < K) :
    centralInterval K ⊆ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h : (1 : ℝ) / (2 * K) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact Set.Ico_subset_Ico (neg_le_neg h) h

theorem abs_le_of_mem_central (K : ℕ) {t : ℝ} (ht : t ∈ centralInterval K) :
    |t| ≤ 1 / (2 * (K : ℝ)) := abs_le.mpr ⟨ht.1, ht.2.le⟩

private lemma fejer_central_lower (K : ℕ) (hK : 0 < K) (t : ℝ)
    (ht : |t| ≤ 1 / (2 * (K : ℝ))) : 4 * (K : ℝ) / Real.pi ^ 2 ≤ fejerKernel K t := by
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [fejerKernel_eq_norm_sq_div K hK]
  have hnorm : 2 * (K : ℝ) / Real.pi ≤ ‖∑ n ∈ range K, e ((n : ℝ) * t)‖ := by
    by_cases hzero : t = 0
    · subst t
      simp only [mul_zero, e_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi hKr.le]
    · have hcap : (K : ℝ) * |t| ≤ 1 / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * (K : ℝ))).mp ht
        linarith only [show 2 * ((K : ℝ) * |t|) ≤ 1 by simpa [mul_assoc, mul_comm, mul_left_comm] using h]
      have habs : |Real.pi * ((K : ℝ) * t)| = Real.pi * ((K : ℝ) * |t|) := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hKr]
      have hs := Real.mul_abs_le_abs_sin (x := Real.pi * ((K : ℝ) * t)) (by
        rw [habs]
        linarith [mul_le_mul_of_nonneg_left hcap Real.pi_pos.le])
      rw [habs, ← mul_assoc (2 / Real.pi), div_mul_cancel₀ _ Real.pi_ne_zero] at hs
      have hgeom : (∑ n ∈ range K, e ((n : ℝ) * t)) * (e t - 1) = e ((K : ℝ) * t) - 1 := by
        simp_rw [mul_comm (_ : ℝ) t, Fourier.e_mul_nat]
        exact geom_sum_mul (e t) K
      have hden : ‖e t - 1‖ ≤ 2 * Real.pi * |t| := by
        simpa [e_zero] using norm_e_sub_le t 0
      have hmul : 4 * ((K : ℝ) * |t|) ≤
          ‖∑ n ∈ range K, e ((n : ℝ) * t)‖ * (2 * Real.pi * |t|) := calc
        _ ≤ 2 * |Real.sin (Real.pi * ((K : ℝ) * t))| := by linarith only [hs]
        _ = ‖∑ n ∈ range K, e ((n : ℝ) * t)‖ * ‖e t - 1‖ := by
          rw [← norm_mul, hgeom, norm_e_sub_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      rw [div_le_iff₀ Real.pi_pos]
      apply le_of_mul_le_mul_right _ (show 0 < 2 * |t| from mul_pos (by norm_num) (abs_pos.mpr hzero))
      nlinarith only [hmul]
  calc
    4 * (K : ℝ) / Real.pi ^ 2 = (2 * (K : ℝ) / Real.pi) ^ 2 / (K : ℝ) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm 2) hKr.le

theorem central_fejer_mass (K : ℕ) (hK : 0 < K) :
    4 / Real.pi^2 ≤ ∫ t in centralInterval K, fejerKernel K t := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let d : ℝ := 1 / (2 * K)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  change 4 / Real.pi^2 ≤ ∫ t in Set.Ico (-d) d, fejerKernel K t
  calc
    _ = ∫ _ in Set.Ico (-d) d, 4 * (K : ℝ) / Real.pi^2 := by
      rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le (by linarith)]
      change 4 / Real.pi^2 = (d - -d) * (4 * (K : ℝ) / Real.pi^2)
      dsimp [d]
      field_simp
      ring
    _ ≤ _ := setIntegral_mono_on (integrable_const _)
      ((continuous_fejer K).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) measurableSet_Ico
      (fun t ht => fejer_central_lower K hK t (abs_le_of_mem_central K ht))

end

end Goldbach.Linnik.Windows
