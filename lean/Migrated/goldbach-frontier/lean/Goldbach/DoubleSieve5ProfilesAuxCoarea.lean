import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieveBoxCount
import Goldbach.DoubleSieveBoxAdditive

/-! Change of variables for continuous prime boxes, including boxes whose limiting slice is null. -/

namespace Goldbach.DS5Profile

open MeasureTheory Set

noncomputable section

/-- Exponent interval density in one coordinate. Endpoints have zero Lebesgue measure. -/
def exponentKernel (ab : ℝ × ℝ) : ℝ → ℝ :=
  (Ioc ab.1 ab.2).indicator fun u => 1 / u

/-- Slice with one coordinate eliminated, in absolute log coordinates. -/
def sliceDensity : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [ab], s => exponentKernel ab s
  | ab :: cd :: l, s => ∫ u in ab.1..ab.2, sliceDensity (cd :: l) (s - u) / u

/-- The physical prime intervals described by an exponent box. -/
def physicalBox (B : ℝ) (l : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  l.map fun ab => (B ^ ab.1, B ^ ab.2)

theorem exponentKernel_measurable (ab : ℝ × ℝ) : Measurable (exponentKernel ab) :=
  (measurable_const.div measurable_id).indicator measurableSet_Ioc

theorem sliceDensity_measurable {l : List (ℝ × ℝ)} (hl : ∀ ab ∈ l, ab.1 ≤ ab.2) :
    Measurable (sliceDensity l) := by
  induction l with
  | nil => exact measurable_const
  | cons ab l ih =>
    cases l with
    | nil => exact exponentKernel_measurable ab
    | cons cd l =>
      have htail := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      exact DSBox.measurable_param_integral (G := fun v u => sliceDensity (cd :: l) (v - u) / u)
        ((htail.comp (measurable_fst.sub measurable_snd)).div measurable_snd)
        (hl ab List.mem_cons_self)

theorem sliceDensity_nonneg {l : List (ℝ × ℝ)}
    (hl : ∀ ab ∈ l, 0 < ab.1 ∧ ab.1 ≤ ab.2) (s : ℝ) : 0 ≤ sliceDensity l s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons ab l ih =>
    have hab := hl ab List.mem_cons_self
    cases l with
    | nil =>
      change 0 ≤ exponentKernel ab s
      by_cases hs : s ∈ Ioc ab.1 ab.2
      · rw [exponentKernel, indicator_of_mem hs]
        exact one_div_nonneg.mpr (hab.1.trans hs.1).le
      · rw [exponentKernel, indicator_of_notMem hs]
    | cons cd l =>
      rw [sliceDensity]
      exact intervalIntegral.integral_nonneg hab.2 fun u hu =>
        div_nonneg (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (s - u))
          (hab.1.le.trans hu.1)

private theorem intervalIntegrable_bounded {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ}
    (hab : a ≤ b) (hC : ∀ u ∈ Ioc a b, |f u| ≤ C) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (Measure.integrableOn_of_bounded (M := C) (by simp)
      hf.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun u hu => by simpa [Real.norm_eq_abs] using hC u hu)))

/-- A bound uniform over moving endpoints in a compact exponent range. -/
theorem sliceDensity_le {l : List (ℝ × ℝ)} {a b : ℝ} (ha : 0 < a)
    (hl : ∀ ab ∈ l, a ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ b) (s : ℝ) :
    sliceDensity l s ≤ (max 1 (1 / a) * max 1 (b / a)) ^ l.length := by
  let C := max 1 (1 / a) * max 1 (b / a)
  have hC : (1 : ℝ) ≤ C := one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)
  have hC' : 1 / a ≤ C := (le_max_right ..).trans
    (le_mul_of_one_le_right ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left ..)) (le_max_left ..))
  have hC'' : b / a ≤ C := (le_max_right ..).trans
    (le_mul_of_one_le_left ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left ..)) (le_max_left ..))
  change sliceDensity l s ≤ C ^ l.length
  induction l generalizing s with
  | nil => simp [sliceDensity]
  | cons ab l ih =>
    have hab := hl ab List.mem_cons_self
    cases l with
    | nil =>
      change exponentKernel ab s ≤ C ^ 1
      rw [pow_one]
      by_cases hs : s ∈ Ioc ab.1 ab.2
      · rw [exponentKernel, indicator_of_mem hs]
        exact (one_div_le_one_div_of_le ha (hab.1.trans hs.1.le)).trans hC'
      · rw [exponentKernel, indicator_of_notMem hs]
        exact zero_le_one.trans hC
    | cons cd l =>
      let L₀ := cd :: l
      let D := C ^ L₀.length
      have htail (p : ℝ × ℝ) (hp : p ∈ L₀) := hl p (List.mem_cons_of_mem _ hp)
      have hg := sliceDensity_measurable (l := L₀) (fun p hp => (htail p hp).2.1)
      have hpt (u : ℝ) (hu : u ∈ Icc ab.1 ab.2) :
          0 ≤ sliceDensity L₀ (s - u) / u ∧ sliceDensity L₀ (s - u) / u ≤ D / a := by
        have hu' : a ≤ u := hab.1.trans hu.1
        have h₀ := sliceDensity_nonneg (l := L₀)
          (fun p hp => ⟨ha.trans_le (htail p hp).1, (htail p hp).2.1⟩) (s - u)
        exact ⟨div_nonneg h₀ (ha.le.trans hu'), div_le_div₀ (by positivity)
          (ih htail (s - u)) ha hu'⟩
      have hInt : IntervalIntegrable (fun u => sliceDensity L₀ (s - u) / u) volume ab.1 ab.2 :=
        intervalIntegrable_bounded ((hg.comp (measurable_const.sub measurable_id)).div measurable_id)
          hab.2.1 fun u hu => by
            change |sliceDensity L₀ (s - u) / u| ≤ D / a
            rw [abs_of_nonneg (hpt u ⟨hu.1.le, hu.2⟩).1]
            exact (hpt u ⟨hu.1.le, hu.2⟩).2
      calc
        sliceDensity (ab :: L₀) s ≤ ∫ _u in ab.1..ab.2, D / a :=
          intervalIntegral.integral_mono_on hab.2.1 hInt intervalIntegrable_const fun u hu => (hpt u hu).2
        _ = D * ((ab.2 - ab.1) / a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        _ ≤ D * C := mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right (by linarith [hab.2.2, hab.1]) ha.le).trans hC'') (by positivity)
        _ = C ^ (ab :: L₀).length := (pow_succ C L₀.length).symm

private theorem integral_rpow_subst {B a b : ℝ} (hB : 1 < B) (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ u in B ^ a..B ^ b, g u) = ∫ s in a..b, (Real.log B * B ^ s) * g (B ^ s) := by
  have hB₀ : 0 < B := by linarith
  have hmono := Real.strictMono_rpow_of_base_gt_one hB
  have hcont : Continuous (fun s : ℝ => B ^ s) := continuous_const.rpow continuous_id (fun _ => Or.inl hB₀.ne')
  have hderiv (s : ℝ) : HasDerivAt (fun v : ℝ => B ^ v) (Real.log B * B ^ s) s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_rpow hB₀
  rw [intervalIntegral.integral_of_le (hmono.monotone hab), intervalIntegral.integral_of_le hab,
    ← hcont.image_Ioc_of_strictMono hmono]
  rw [integral_image_eq_integral_abs_deriv_smul (f := fun s : ℝ => B ^ s) measurableSet_Ioc
    (fun s _ => (hderiv s).hasDerivWithinAt)
    hmono.injective.injOn g]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [abs_of_pos (mul_pos (Real.log_pos hB) (Real.rpow_pos_of_pos hB₀ _)), smul_eq_mul]

private theorem logCount_cons {B : ℝ} (hB : 1 < B) (ab : ℝ × ℝ) {l : List (ℝ × ℝ)}
    (hab : 0 < ab.1 ∧ ab.1 ≤ ab.2) (s : ℝ) :
    DSBox.cont (physicalBox B (ab :: l)) (B ^ s) =
      ∫ u in ab.1..ab.2, B ^ u / u * DSBox.cont (physicalBox B l) (B ^ (s - u)) := by
  have hB₀ : 0 < B := by linarith
  change DSBox.cont ((B ^ ab.1, B ^ ab.2) :: physicalBox B l) (B ^ s) = _
  rw [DSBox.cont_cons, integral_rpow_subst hB hab.2]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [uIcc_of_le hab.2] at hu
  rw [Real.log_rpow hB₀, ← Real.rpow_sub hB₀]
  field_simp [(hab.1.trans_le hu.1).ne', (Real.log_pos hB).ne']

private theorem integral_slice_single {B a b s t : ℝ} (hB : 1 < B) (ha : 0 < a)
    (hab : a ≤ b) (hst : s ≤ t) :
    (∫ u in a..b, B ^ u / u * (if 1 ≤ B ^ (t - u) then 1 else (0 : ℝ))) -
       (∫ u in a..b, B ^ u / u * (if 1 ≤ B ^ (s - u) then 1 else (0 : ℝ))) =
      ∫ u in s..t, B ^ u * exponentKernel (a, b) u := by
  classical
  have hmono := Real.strictMono_rpow_of_base_gt_one hB
  have he (v u : ℝ) : (1 : ℝ) ≤ B ^ (v - u) ↔ u ≤ v := by
    rw [← Real.rpow_zero B, hmono.le_iff_le, sub_nonneg]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hst, he,
    mul_ite, mul_one, mul_zero, exponentKernel, ← Set.indicator_mul_right,
    mul_one_div]
  change (∫ u in Ioc a b, (Iic t).indicator (fun u => B ^ u / u) u) -
      (∫ u in Ioc a b, (Iic s).indicator (fun u => B ^ u / u) u) =
      ∫ u in Ioc s t, (Ioc a b).indicator (fun u => B ^ u / u) u
  have hint : IntegrableOn (fun u => B ^ u / u) (Ioc a b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuous_const.rpow continuous_id (fun _ => Or.inl (by linarith : B ≠ 0))).continuousOn.div
      continuousOn_id fun u hu => (ha.trans_le hu.1).ne'
  rw [← integral_sub (hint.indicator measurableSet_Iic) (hint.indicator measurableSet_Iic)]
  have hfun : (fun u => (Iic t).indicator (fun u => B ^ u / u) u -
      (Iic s).indicator (fun u => B ^ u / u) u) = (Ioc s t).indicator (fun u => B ^ u / u) := by
    ext u
    simp only [indicator_apply, mem_Iic, mem_Ioc]
    split_ifs <;> simp_all <;> linarith
  rw [hfun, setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc, inter_comm]

private theorem interval_integral_swap {f : ℝ → ℝ → ℝ} {a b s t C : ℝ}
    (hab : a ≤ b) (hst : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hC : ∀ u ∈ Ioc a b, ∀ v ∈ Ioc s t, |f u v| ≤ C) :
    (∫ u in a..b, ∫ v in s..t, f u v) = ∫ v in s..t, ∫ u in a..b, f u v := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hst]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hm : MeasurableSet (Ioc a b ×ˢ Ioc s t) := measurableSet_Ioc.prod measurableSet_Ioc
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable
    ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall fun uv huv => ?_))
  · rw [Measure.prod_prod]
    rw [Real.volume_Ioc, Real.volume_Ioc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  · rw [Real.norm_eq_abs]
    exact hC _ huv.1 _ huv.2

private theorem log_cont_increment {B a b : ℝ} (hB : 1 < B) (ha : 0 < a)
    {l : List (ℝ × ℝ)} (hne : l ≠ []) (hl : ∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b)
    {s t : ℝ} (hst : s ≤ t) :
    DSBox.cont (physicalBox B l) (B ^ t) - DSBox.cont (physicalBox B l) (B ^ s) =
      ∫ v in s..t, B ^ v * sliceDensity l v := by
  have hB₀ : 0 < B := by linarith
  have hmono := Real.strictMono_rpow_of_base_gt_one hB
  have hcont : Measurable fun v : ℝ => B ^ v :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl hB₀.ne')).measurable
  induction l generalizing s t with
  | nil => exact (hne rfl).elim
  | cons ab l ih =>
    have hab₀ := hl ab List.mem_cons_self
    have hab : 0 < ab.1 ∧ ab.1 ≤ ab.2 := ⟨ha.trans_le hab₀.1, hab₀.2.1⟩
    rw [logCount_cons hB ab hab, logCount_cons hB ab hab]
    cases l with
    | nil =>
      simp only [physicalBox, List.map_nil, DSBox.cont_nil, sliceDensity]
      exact integral_slice_single hB hab.1 hab.2 hst
    | cons cd l =>
      let L₀ := cd :: l
      let C (u : ℝ) := DSBox.cont (physicalBox B L₀) u
      let M := (max 1 (1 / a) * max 1 (b / a)) ^ L₀.length
      have htail (p : ℝ × ℝ) (hp : p ∈ L₀) := hl p (List.mem_cons_of_mem _ hp)
      have hpos (p : ℝ × ℝ) (hp : p ∈ L₀) : 0 < p.1 ∧ p.1 ≤ p.2 :=
        ⟨ha.trans_le (htail p hp).1, (htail p hp).2.1⟩
      have hphys (p : ℝ × ℝ) (hp : p ∈ physicalBox B L₀) : 1 < p.1 ∧ p.1 ≤ p.2 := by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact ⟨Real.one_lt_rpow hB (hpos q hq).1, hmono.monotone (hpos q hq).2⟩
      obtain ⟨hCmono, hC₀, hCmax⟩ := DSBox.cont_props hphys
      have hM₀ := DSBox.massC_nonneg hphys
      have hG (v : ℝ) : IntervalIntegrable (fun u => B ^ u / u * C (B ^ (v - u)))
          volume ab.1 ab.2 := by
        have hCm : Measurable C := hCmono.measurable
        apply intervalIntegrable_bounded ((hcont.div measurable_id).mul (hCm.comp (hcont.comp
          (measurable_const.sub measurable_id)))) hab.2 (C := B ^ ab.2 / a * DSBox.massC (physicalBox B L₀))
        intro u hu
        have hua : a ≤ u := hab₀.1.trans hu.1.le
        change |B ^ u / u * DSBox.cont (physicalBox B L₀) (B ^ (v - u))| ≤ _
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hB₀.le _) (ha.le.trans hua)) (hC₀ _))]
        exact mul_le_mul (div_le_div₀ (by positivity) (hmono.monotone hu.2) ha hua) (hCmax _)
          (hC₀ _) (by positivity)
      rw [← intervalIntegral.integral_sub (hG t) (hG s)]
      have hpoint (u : ℝ) : B ^ u / u * C (B ^ (t - u)) - B ^ u / u * C (B ^ (s - u)) =
          ∫ v in s..t, B ^ v * (sliceDensity L₀ (v - u) / u) := by
        rw [← mul_sub, ih (by simp) htail (sub_le_sub_right hst u),
          ← intervalIntegral.integral_comp_sub_right _ u, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v _
        dsimp only [L₀]
        rw [Real.rpow_sub hB₀]
        by_cases hu : u = 0
        · simp [hu]
        · field_simp [(Real.rpow_pos_of_pos hB₀ u).ne']
      rw [intervalIntegral.integral_congr (fun u _ => hpoint u)]
      have hslice := sliceDensity_measurable (l := L₀) fun p hp => (hpos p hp).2
      let f (u v : ℝ) := B ^ v * (sliceDensity L₀ (v - u) / u)
      have hmeas : Measurable (Function.uncurry f) := (hcont.comp measurable_snd).mul
        ((hslice.comp (measurable_snd.sub measurable_fst)).div measurable_fst)
      have hbound (u : ℝ) (hu : u ∈ Ioc ab.1 ab.2) (v : ℝ) (hv : v ∈ Ioc s t) :
          |f u v| ≤ B ^ t * (M / a) := by
        have hua : a ≤ u := hab₀.1.trans hu.1.le
        have hnonneg := sliceDensity_nonneg hpos (v - u)
        have hle : sliceDensity L₀ (v - u) ≤ M := sliceDensity_le ha htail _
        dsimp [f]
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hB₀.le _) (div_nonneg hnonneg (ha.le.trans hua)))]
        exact mul_le_mul (hmono.monotone hv.2) (div_le_div₀ (by positivity) hle ha hua)
          (div_nonneg hnonneg (ha.le.trans hua)) (by positivity)
      rw [interval_integral_swap hab.2 hst hmeas hbound]
      exact intervalIntegral.integral_congr fun v _ =>
        intervalIntegral.integral_const_mul (B ^ v) _

/-- Exact continuous coarea in the original output variable. It is an identity of increments,
so it also applies to closed endpoints and degenerate boxes. -/
theorem box_coarea {B a b v₁ v₂ : ℝ} (hB : 1 < B) (ha : 0 < a)
    {l : List (ℝ × ℝ)} (hne : l ≠ []) (hl : ∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b)
    (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) :
    Real.log B * (DSBox.cont (physicalBox B l) v₂ - DSBox.cont (physicalBox B l) v₁) =
      ∫ v in v₁..v₂, sliceDensity l (Real.log v / Real.log B) := by
  have hB₀ : 0 < B := by linarith
  have hlog := Real.log_pos hB
  let s (v : ℝ) := Real.log v / Real.log B
  have hs (v : ℝ) (hv : 0 < v) : B ^ s v = v := by
    rw [Real.rpow_def_of_pos hB₀, show Real.log B * s v = Real.log v by dsimp [s]; field_simp,
      Real.exp_log hv]
  have hst : s v₁ ≤ s v₂ := div_le_div_of_nonneg_right (Real.log_le_log hv₁ hv) hlog.le
  have h := log_cont_increment hB ha hne hl hst
  rw [hs v₁ hv₁, hs v₂ (hv₁.trans_le hv)] at h
  nth_rw 2 [← hs v₁ hv₁, ← hs v₂ (hv₁.trans_le hv)]
  rw [h, integral_rpow_subst hB hst, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [Real.log_rpow hB₀, mul_div_cancel_right₀ _ hlog.ne']
  ring

end

end Goldbach.DS5Profile
