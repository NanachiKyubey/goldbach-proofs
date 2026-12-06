import Goldbach.SieveRange4MeanAuxSquare

/-! The limit of the mark term with the eligibility cut: ramps, box-integral monotonicity and the
approximation of the clipped leaf by continuous leaves. -/

namespace Goldbach.SieveRange4Mean

open Finset Filter MeasureTheory
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open scoped Classical Interval Topology

noncomputable section

/-! ### Box integrals of bounded measurable leaves -/

/-- Bounded measurable leaves give bounded measurable box integrals. -/
lemma intBox_meas_bdd {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ s, |g s| ≤ K) :
    ∀ bs : List ℕ, (∀ b ∈ bs, 1 ≤ b) →
      Measurable (sr4IntBox g bs) ∧ ∃ K' : ℝ, ∀ s, |sr4IntBox g bs s| ≤ K'
  | [], _ => ⟨hg, K, hK⟩
  | b :: bs, hb => by
    obtain ⟨hm, K', hK'⟩ := intBox_meas_bdd hg hK bs
      (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb b List.mem_cons_self
    have ha : (0 : ℝ) < (b : ℝ) / 1001 := by positivity
    have hle : (b : ℝ) / 1001 ≤ ((b : ℝ) + 1) / 1001 := by linarith
    refine ⟨?_, K' / ((b : ℝ) / 1001) * (((b : ℝ) + 1) / 1001 - (b : ℝ) / 1001), fun s => ?_⟩
    · have heq : sr4IntBox g (b :: bs) = fun s =>
          ∫ u in Set.Ioc ((b : ℝ) / 1001) (((b : ℝ) + 1) / 1001), sr4IntBox g bs (s - u) / u := by
        funext s
        rw [intBox_cons, intervalIntegral.integral_of_le hle]
      rw [heq]
      have hmeas : Measurable (fun p : ℝ × ℝ => sr4IntBox g bs (p.1 - p.2) / p.2) :=
        (hm.comp (measurable_fst.sub measurable_snd)).div measurable_snd
      exact (hmeas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc ((b : ℝ) / 1001) (((b : ℝ) + 1) / 1001)))).measurable
    · rw [intBox_cons]
      have key := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (b : ℝ) / 1001) (b := ((b : ℝ) + 1) / 1001) (C := K' / ((b : ℝ) / 1001))
        (f := fun u => sr4IntBox g bs (s - u) / u) (fun u hu => by
          rw [Set.uIoc_of_le hle] at hu
          have hu0 : 0 < u := ha.trans hu.1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0]
          exact div_le_div₀ ((abs_nonneg _).trans (hK' (s - u))) (hK' (s - u)) ha hu.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at key
      exact key

/-- Integrability of the inner leaf integrand of a bounded measurable weight. -/
lemma intBox_integrable {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ s, |g s| ≤ K)
    {b : ℕ} (hb : 1 ≤ b) {bs : List ℕ} (hbs : ∀ c ∈ bs, 1 ≤ c) (s : ℝ) :
    IntervalIntegrable (fun u => sr4IntBox g bs (s - u) / u) volume
      ((b : ℝ) / 1001) (((b : ℝ) + 1) / 1001) := by
  obtain ⟨hm, K', hK'⟩ := intBox_meas_bdd hg hK bs hbs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha : (0 : ℝ) < (b : ℝ) / 1001 := by positivity
  have hle : (b : ℝ) / 1001 ≤ ((b : ℝ) + 1) / 1001 := by linarith
  have hmeas : Measurable (fun u : ℝ => sr4IntBox g bs (s - u) / u) :=
    (hm.comp (measurable_const.sub measurable_id)).div measurable_id
  refine (intervalIntegrable_const (c := K' / ((b : ℝ) / 1001))).mono_fun'
    hmeas.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Set.uIoc_of_le hle] at hu
  have hu0 : 0 < u := ha.trans hu.1
  show ‖sr4IntBox g bs (s - u) / u‖ ≤ K' / ((b : ℝ) / 1001)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0]
  exact div_le_div₀ ((abs_nonneg _).trans (hK' (s - u))) (hK' (s - u)) ha hu.1.le

/-- Monotonicity of the box integral in a bounded measurable leaf. -/
lemma intBox_mono {g₁ g₂ : ℝ → ℝ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) {K₁ K₂ : ℝ}
    (hK₁ : ∀ s, |g₁ s| ≤ K₁) (hK₂ : ∀ s, |g₂ s| ≤ K₂) (hle : ∀ s, g₁ s ≤ g₂ s) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, 1 ≤ b) → ∀ s, sr4IntBox g₁ bs s ≤ sr4IntBox g₂ bs s
  | [], _, s => hle s
  | b :: bs, hb, s => by
    have hbs : ∀ c ∈ bs, 1 ≤ c := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hb0 := hb b List.mem_cons_self
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have ha : (0 : ℝ) < (b : ℝ) / 1001 := by positivity
    have hab : (b : ℝ) / 1001 ≤ ((b : ℝ) + 1) / 1001 := by linarith
    rw [intBox_cons, intBox_cons]
    refine intervalIntegral.integral_mono_on hab (intBox_integrable h₁ hK₁ hb0 hbs s)
      (intBox_integrable h₂ hK₂ hb0 hbs s) fun u hu => ?_
    exact div_le_div_of_nonneg_right (intBox_mono h₁ h₂ hK₁ hK₂ hle bs hbs (s - u))
      (ha.trans_le hu.1).le

/-- Subtractive form of the monotonicity: if `g₁ - g₂ ≤ g₃` pointwise, the same holds for the
box integrals. -/
lemma intBox_sub_le {g₁ g₂ g₃ : ℝ → ℝ} (h₁ : Measurable g₁) (h₂ : Measurable g₂)
    (h₃ : Measurable g₃) {K₁ K₂ K₃ : ℝ}
    (hK₁ : ∀ s, |g₁ s| ≤ K₁) (hK₂ : ∀ s, |g₂ s| ≤ K₂) (hK₃ : ∀ s, |g₃ s| ≤ K₃)
    (hle : ∀ s, g₁ s - g₂ s ≤ g₃ s) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, 1 ≤ b) →
      ∀ s, sr4IntBox g₁ bs s - sr4IntBox g₂ bs s ≤ sr4IntBox g₃ bs s
  | [], _, s => hle s
  | b :: bs, hb, s => by
    have hbs : ∀ c ∈ bs, 1 ≤ c := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hb0 := hb b List.mem_cons_self
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have ha : (0 : ℝ) < (b : ℝ) / 1001 := by positivity
    have hab : (b : ℝ) / 1001 ≤ ((b : ℝ) + 1) / 1001 := by linarith
    rw [intBox_cons, intBox_cons, intBox_cons, ← intervalIntegral.integral_sub
      (intBox_integrable h₁ hK₁ hb0 hbs s) (intBox_integrable h₂ hK₂ hb0 hbs s)]
    refine intervalIntegral.integral_mono_on hab
      ((intBox_integrable h₁ hK₁ hb0 hbs s).sub (intBox_integrable h₂ hK₂ hb0 hbs s))
      (intBox_integrable h₃ hK₃ hb0 hbs s) fun u hu => ?_
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (intBox_sub_le h₁ h₂ h₃ hK₁ hK₂ hK₃ hle bs hbs (s - u)) (ha.trans_le hu.1).le

/-! ### The ramps at the eligibility threshold `3/7`

`3/7 = 1 - 572/1001` is the value of `s = 1 - Σ u` at which the mark of cell sum `Σ u = 4/7`
stops being eligible. -/

/-- A continuous ramp, `0` for `s ≤ 3/7` and `1` for `s ≥ 3/7 + δ`. -/
def ramp (δ s : ℝ) : ℝ := max 0 (min 1 ((s - 3 / 7) / δ))

lemma ramp_continuous (δ : ℝ) : Continuous (ramp δ) := by
  unfold ramp
  fun_prop

lemma ramp_nonneg (δ s : ℝ) : 0 ≤ ramp δ s := le_max_left _ _

lemma ramp_le_one (δ s : ℝ) : ramp δ s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (ramp δ) := fun s t hst =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hδ.le))

lemma ramp_of_le {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (h : s ≤ 3 / 7) : ramp δ s = 0 := by
  unfold ramp
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma ramp_of_ge {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (h : 3 / 7 + δ ≤ s) : ramp δ s = 1 := by
  unfold ramp
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ hδ]
  linarith

/-- The upper and lower leaves, continuous in `s`. -/
def gPlus (δ s : ℝ) : ℝ := clampWeight sr4F s * ramp δ (s + δ)

def gMinus (δ s : ℝ) : ℝ := clampWeight sr4F s * ramp δ (s - δ)

/-- The width of the transition zone. -/
def bump (δ s : ℝ) : ℝ := ramp δ (s + δ) - ramp δ (s - δ)

lemma bump_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 ≤ bump δ s :=
  sub_nonneg.mpr (ramp_mono hδ (by linarith))

lemma bump_le_one (δ s : ℝ) : bump δ s ≤ 1 := by
  unfold bump
  linarith [ramp_le_one δ (s + δ), ramp_nonneg δ (s - δ)]

lemma bump_continuous (δ : ℝ) : Continuous (bump δ) :=
  ((ramp_continuous δ).comp (continuous_id.add continuous_const)).sub
    ((ramp_continuous δ).comp (continuous_id.sub continuous_const))

lemma gPlus_sub_gMinus (δ s : ℝ) :
    gPlus δ s - gMinus δ s = clampWeight sr4F s * bump δ s := by
  unfold gPlus gMinus bump
  ring

/-- The translation trick: `ramp (c - u + δ) - ramp (c - u - δ)` is a difference of a ramp and
its translate by `2 δ`, so its integral over any interval is at most `2 δ`. -/
lemma bump_integral_le {δ : ℝ} (hδ : 0 < δ) (c a a' : ℝ) :
    ∫ u in a..a', bump δ (c - u) ≤ 2 * δ := by
  set f : ℝ → ℝ := fun u => ramp δ (c - u + δ) with hf
  have hfc : Continuous f := (ramp_continuous δ).comp
    ((continuous_const.sub continuous_id).add continuous_const)
  have hshift : ∀ u, bump δ (c - u) = f u - f (u + 2 * δ) := by
    intro u
    simp only [bump, hf]
    congr 2
    ring
  simp_rw [hshift]
  have hfi : ∀ x y, IntervalIntegrable f volume x y := fun x y => hfc.intervalIntegrable x y
  have hfi2 : IntervalIntegrable (fun u => f (u + 2 * δ)) volume a a' :=
    (hfc.comp (continuous_id.add continuous_const)).intervalIntegrable a a'
  rw [intervalIntegral.integral_sub (hfi a a') hfi2]
  have h2 : (∫ u in a..a', f (u + 2 * δ)) = ∫ u in a + 2 * δ..a' + 2 * δ, f u :=
    intervalIntegral.integral_comp_add_right f (2 * δ)
  rw [h2, intervalIntegral.integral_interval_sub_interval_comm (hfi a a') (hfi _ _)
    (hfi a (a + 2 * δ))]
  have h3 : (∫ u in a..a + 2 * δ, f u) ≤ 2 * δ := by
    have := intervalIntegral.integral_mono_on (a := a) (b := a + 2 * δ) (by linarith)
      (hfi a (a + 2 * δ)) (intervalIntegrable_const (c := (1 : ℝ)))
      (f := f) (g := fun _ => (1 : ℝ)) (fun u _ => ramp_le_one _ _)
    simpa using this.trans_eq (by simp)
  have h4 : 0 ≤ ∫ u in a'..a' + 2 * δ, f u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => ramp_nonneg _ _
  linarith

/-! ### The clamped density and the clipped leaf -/

/-- The clamped density is continuous, nonnegative and bounded everywhere. -/
lemma Ft_continuous (hdelay : sr3_delay) : Continuous (clampWeight sr4F) :=
  clampWeight_continuous (density_continuous hdelay)

lemma Ft_nonneg (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) (s : ℝ) :
    0 ≤ clampWeight sr4F s :=
  hF _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma Ft_le {F : ℝ} (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |sr4F s| ≤ F) (s : ℝ) :
    |clampWeight sr4F s| ≤ F :=
  hF _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma gPlus_continuous (hdelay : sr3_delay) (δ : ℝ) : Continuous (gPlus δ) :=
  (Ft_continuous hdelay).mul
    ((ramp_continuous δ).comp (continuous_id.add continuous_const))

lemma gMinus_continuous (hdelay : sr3_delay) (δ : ℝ) : Continuous (gMinus δ) :=
  (Ft_continuous hdelay).mul
    ((ramp_continuous δ).comp (continuous_id.sub continuous_const))

lemma gPlus_nonneg (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) (δ s : ℝ) :
    0 ≤ gPlus δ s := mul_nonneg (Ft_nonneg hF s) (ramp_nonneg _ _)

lemma gMinus_nonneg (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) (δ s : ℝ) :
    0 ≤ gMinus δ s := mul_nonneg (Ft_nonneg hF s) (ramp_nonneg _ _)

lemma gPlus_le_Ft (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) (δ s : ℝ) :
    gPlus δ s ≤ clampWeight sr4F s := mul_le_of_le_one_right (Ft_nonneg hF s) (ramp_le_one _ _)

lemma gMinus_le_Ft (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) (δ s : ℝ) :
    gMinus δ s ≤ clampWeight sr4F s := mul_le_of_le_one_right (Ft_nonneg hF s) (ramp_le_one _ _)

lemma abs_gPlus_le {F : ℝ} (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s)
    (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |sr4F s| ≤ F) (δ s : ℝ) : |gPlus δ s| ≤ F := by
  rw [abs_of_nonneg (gPlus_nonneg hF0 δ s)]
  exact (gPlus_le_Ft hF0 δ s).trans ((le_abs_self _).trans (Ft_le hF s))

lemma abs_gMinus_le {F : ℝ} (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s)
    (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |sr4F s| ≤ F) (δ s : ℝ) : |gMinus δ s| ≤ F := by
  rw [abs_of_nonneg (gMinus_nonneg hF0 δ s)]
  exact (gMinus_le_Ft hF0 δ s).trans ((le_abs_self _).trans (Ft_le hF s))

/-- The leaf of the limit, with the density replaced by its clamped extension. -/
def clipT (s : ℝ) : ℝ := if 3 / 7 ≤ s then clampWeight sr4F s else 0

lemma clipT_measurable (hdelay : sr3_delay) : Measurable clipT :=
  Measurable.ite (measurableSet_Ici (a := (3 / 7 : ℝ))) (Ft_continuous hdelay).measurable
    measurable_const

lemma abs_clipT_le {F : ℝ} (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |sr4F s| ≤ F) (s : ℝ) :
    |clipT s| ≤ F := by
  unfold clipT
  split_ifs
  · exact Ft_le hF s
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hF (1 : ℝ) ⟨by norm_num, le_rfl⟩)

lemma gMinus_le_clipT (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) : gMinus δ s ≤ clipT s := by
  unfold clipT
  split_ifs with h
  · exact gMinus_le_Ft hF δ s
  · have : ramp δ (s - δ) = 0 := ramp_of_le hδ (by linarith [not_le.mp h])
    simp [gMinus, this]

lemma clipT_le_gPlus (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) : clipT s ≤ gPlus δ s := by
  unfold clipT
  split_ifs with h
  · have : ramp δ (s + δ) = 1 := ramp_of_ge hδ (by linarith)
    simp [gPlus, this]
  · exact gPlus_nonneg hF δ s

lemma intBox_clip_eq {b : List ℕ} (hb : b ∈ sr4MarkBoxes) :
    sr4IntBox sr4Clip b 1 = sr4IntBox clipT b 1 :=
  intBox_congr b 1 fun v hv => by
    have hv' := box_range hb hv
    simp only [sr4Clip, clipT, clampWeight_eq hv']

/-! ### The width of the transition zone -/

lemma bump_leaf_measurable (δ K : ℝ) : Measurable (fun t => K * bump δ t) :=
  (continuous_const.mul (bump_continuous δ)).measurable

lemma bump_leaf_bound {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    |K * bump δ t| ≤ K := by
  rw [abs_of_nonneg (mul_nonneg hK (bump_nonneg hδ t))]
  exact mul_le_of_le_one_right hK (bump_le_one δ t)

/-- A leaf `K * bump δ` has box integral at most `14 K δ` on every nonempty box with cells
`≥ 143` (so `1 / u ≤ 7`): the innermost integral is at most `7 · 2 δ`, and each further level
multiplies by at most `7 / 1001 ≤ 1`. -/
lemma intBox_bump_le {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ (bs : List ℕ) (b : ℕ), (∀ c ∈ b :: bs, 143 ≤ c) →
      ∀ s, sr4IntBox (fun t => K * bump δ t) (b :: bs) s ≤ 14 * K * δ
  | [], b, hb, s => by
    have hbn : 143 ≤ b := hb b List.mem_cons_self
    have hb143 : (143 : ℝ) ≤ b := by exact_mod_cast hbn
    have hab : (b : ℝ) / 1001 ≤ ((b : ℝ) + 1) / 1001 := by linarith
    have ha : (1 : ℝ) / 7 ≤ (b : ℝ) / 1001 := by linarith
    have hint : IntervalIntegrable (fun u => K * bump δ (s - u) / u) volume
        ((b : ℝ) / 1001) (((b : ℝ) + 1) / 1001) :=
      intBox_integrable (bump_leaf_measurable δ K) (bump_leaf_bound hδ hK)
        (by omega : 1 ≤ b) (bs := []) (fun c hc => by simp at hc) s
    rw [intBox_cons]
    calc (∫ u in (b : ℝ) / 1001..((b : ℝ) + 1) / 1001, sr4IntBox (fun t => K * bump δ t) [] (s - u) / u)
        ≤ ∫ u in (b : ℝ) / 1001..((b : ℝ) + 1) / 1001, 7 * K * bump δ (s - u) := by
          refine intervalIntegral.integral_mono_on hab hint
            (((continuous_const.mul ((bump_continuous δ).comp
              (continuous_const.sub continuous_id)))).intervalIntegrable _ _) fun u hu => ?_
          have hu0 : (1 : ℝ) / 7 ≤ u := ha.trans hu.1
          have hb0 : 0 ≤ K * bump δ (s - u) := mul_nonneg hK (bump_nonneg hδ _)
          show K * bump δ (s - u) / u ≤ 7 * K * bump δ (s - u)
          rw [div_le_iff₀ (by linarith)]
          nlinarith
      _ = 7 * K * ∫ u in (b : ℝ) / 1001..((b : ℝ) + 1) / 1001, bump δ (s - u) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 7 * K * (2 * δ) :=
          mul_le_mul_of_nonneg_left (bump_integral_le hδ s _ _) (by positivity)
      _ = 14 * K * δ := by ring
  | c :: cs, b, hb, s => by
    have hbn : 143 ≤ b := hb b List.mem_cons_self
    have hb143 : (143 : ℝ) ≤ b := by exact_mod_cast hbn
    have hab : (b : ℝ) / 1001 ≤ ((b : ℝ) + 1) / 1001 := by linarith
    have ha : (1 : ℝ) / 7 ≤ (b : ℝ) / 1001 := by linarith
    have ih := intBox_bump_le hδ hK cs c (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hint := intBox_integrable (bump_leaf_measurable δ K) (bump_leaf_bound hδ hK)
      (by omega : 1 ≤ b) (bs := c :: cs) (fun x hx => by
        have := hb x (List.mem_cons_of_mem _ hx)
        omega) s
    rw [intBox_cons]
    calc (∫ u in (b : ℝ) / 1001..((b : ℝ) + 1) / 1001,
          sr4IntBox (fun t => K * bump δ t) (c :: cs) (s - u) / u)
        ≤ ∫ _u in (b : ℝ) / 1001..((b : ℝ) + 1) / 1001, 7 * (14 * K * δ) := by
          refine intervalIntegral.integral_mono_on hab hint
            intervalIntegrable_const fun u hu => ?_
          have hu0 : (1 : ℝ) / 7 ≤ u := ha.trans hu.1
          have hM : 0 ≤ 14 * K * δ := by positivity
          calc sr4IntBox (fun t => K * bump δ t) (c :: cs) (s - u) / u
              ≤ 14 * K * δ / u := div_le_div_of_nonneg_right (ih _) (by linarith)
            _ ≤ 7 * (14 * K * δ) := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith
      _ = 7 * (14 * K * δ) * (1 / 1001) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ 14 * K * δ := by
          have hM : 0 ≤ 14 * K * δ := by positivity
          nlinarith

/-- The sandwich of a mark box: the box integrals of the two continuous leaves enclose the
clipped one, and their difference is at most `14 F δ`. -/
lemma intBox_sandwich (hdelay : sr3_delay) (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s)
    {F : ℝ} (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |sr4F s| ≤ F) {δ : ℝ} (hδ : 0 < δ)
    {b : List ℕ} (hb : b ∈ sr4MarkBoxes) :
    sr4IntBox (gMinus δ) b 1 ≤ sr4IntBox sr4Clip b 1 ∧
    sr4IntBox sr4Clip b 1 ≤ sr4IntBox (gPlus δ) b 1 ∧
    sr4IntBox (gPlus δ) b 1 - sr4IntBox (gMinus δ) b 1 ≤ 14 * F * δ := by
  obtain ⟨hlen1, -, hcells, -, -⟩ := markBoxes_props hb
  have hb1 : ∀ c ∈ b, 1 ≤ c := fun c hc => by have := (hcells c hc).1; omega
  have hFnn : 0 ≤ F := (abs_nonneg _).trans (hF 1 ⟨by norm_num, le_rfl⟩)
  rw [intBox_clip_eq hb]
  refine ⟨intBox_mono (gMinus_continuous hdelay δ).measurable (clipT_measurable hdelay)
      (abs_gMinus_le hF0 hF δ) (abs_clipT_le hF) (gMinus_le_clipT hF0 hδ) b hb1 1,
    intBox_mono (clipT_measurable hdelay) (gPlus_continuous hdelay δ).measurable
      (abs_clipT_le hF) (abs_gPlus_le hF0 hF δ) (clipT_le_gPlus hF0 hδ) b hb1 1, ?_⟩
  obtain ⟨c, cs, rfl⟩ : ∃ c cs, b = c :: cs := by
    cases b with
    | nil => simp at hlen1
    | cons c cs => exact ⟨c, cs, rfl⟩
  have h := intBox_sub_le (g₁ := gPlus δ) (g₂ := gMinus δ) (g₃ := fun t => F * bump δ t)
    (gPlus_continuous hdelay δ).measurable (gMinus_continuous hdelay δ).measurable
    (bump_leaf_measurable δ F) (abs_gPlus_le hF0 hF δ) (abs_gMinus_le hF0 hF δ)
    (bump_leaf_bound hδ hFnn) (fun t => by
      rw [gPlus_sub_gMinus]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Ft_le hF t)) (bump_nonneg hδ t))
    (c :: cs) hb1 1
  exact h.trans (intBox_bump_le hδ hFnn cs c (fun v hv => (hcells v hv).1) 1)

/-! ### Exact eligibility of the cofactor interval

For a divisor `d` and a cofactor `m` with `n = d m ∈ (x/4, x/2]`, the mark of `d` is eligible iff
`d ^ 1001 ≤ n ^ 572`. If `d ^ 1001 ≤ (x/4) ^ 572` every cofactor is eligible, and if
`(x/2) ^ 572 < d ^ 1001` none is. In between there is a window of width `O(1 / log x)` in
`s_d = 1 - log d / log x`, which the ramps absorb. -/

lemma real_le_half_of_mem_I {X n : ℕ} (hn : n ∈ srI X) : (n : ℝ) ≤ x X / 2 := by
  have h := (mem_Ioc.mp hn).2
  have h' : (n : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by exact_mod_cast h
  have h2 := Nat.cast_div_le (m := X) (n := 2) (α := ℝ)
  unfold x
  simpa using h'.trans h2

/-- Every cofactor is eligible when `d ^ 1001 ≤ (x/4) ^ 572`. -/
lemma rcE_eq_rc {X d : ℕ} (hd : 0 < d) (h : (d : ℝ) ^ 1001 ≤ (x X / 4) ^ 572) :
    rcE X d = rc X d := by
  unfold rcE rc sr2RoughCount
  rw [cofactor_interval]
  refine sum_congr rfl fun m hm => ?_
  have hn : d * m ∈ srI X := (SieveRangePieces.mem_prod_I hd).mpr hm
  have hlo : x X / 4 < ((d * m : ℕ) : ℝ) := real_gt_of_mem_I hn
  have hx : 0 ≤ x X / 4 := by unfold x; positivity
  have hel : d ^ 1001 ≤ (d * m) ^ 572 := by
    have h3 : (d : ℝ) ^ 1001 ≤ ((d * m : ℕ) : ℝ) ^ 572 :=
      h.trans (pow_le_pow_left₀ hx hlo.le 572)
    refine Nat.cast_le (α := ℝ).mp ?_
    rw [Nat.cast_pow, Nat.cast_pow]
    exact h3
  rw [if_pos hel, mul_one]

/-- No cofactor is eligible when `(x/2) ^ 572 < d ^ 1001`. -/
lemma rcE_eq_zero {X d : ℕ} (hd : 0 < d) (h : (x X / 2) ^ 572 < (d : ℝ) ^ 1001) :
    rcE X d = 0 := by
  unfold rcE
  refine sum_eq_zero fun m hm => ?_
  have hn : d * m ∈ srI X := (SieveRangePieces.mem_prod_I hd).mpr hm
  have hhi := real_le_half_of_mem_I hn
  have hnel : ¬ d ^ 1001 ≤ (d * m) ^ 572 := by
    intro hel
    have h1 : (d : ℝ) ^ 1001 ≤ ((d * m : ℕ) : ℝ) ^ 572 := by
      have h4 := (Nat.cast_le (α := ℝ)).mpr hel
      rwa [Nat.cast_pow, Nat.cast_pow] at h4
    have h2 : ((d * m : ℕ) : ℝ) ^ 572 ≤ (x X / 2) ^ 572 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 572
    exact absurd (h1.trans h2) (not_le.mpr h)
  rw [if_neg hnel, mul_zero]

/-- The exponent form of full eligibility: `s_d ≥ 3/7 + δ` and `log x` large. -/
lemma elig_full {X d : ℕ} {δ : ℝ} (hx : 1 < x X) (hd : 0 < d)
    (hδ : 4 / 7 * Real.log 4 ≤ δ * Real.log (x X))
    (hs : 3 / 7 + δ ≤ 1 - primeExponent X d) : (d : ℝ) ^ 1001 ≤ (x X / 4) ^ 572 := by
  have hlx : 0 < Real.log (x X) := Real.log_pos hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hx4 : (0 : ℝ) < x X / 4 := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div (zero_lt_one.trans hx).ne' (by norm_num)]
  have h1 : Real.log d ≤ 4 / 7 * Real.log (x X) - δ * Real.log (x X) := by
    have h := hs
    unfold primeExponent at h
    have h2 : Real.log d / Real.log (x X) ≤ 4 / 7 - δ := by linarith
    rw [div_le_iff₀ hlx] at h2
    linarith
  push_cast
  linarith

/-- The exponent form of no eligibility: `s_d < 3/7`. -/
lemma elig_none {X d : ℕ} (hx : 1 < x X) (hd : 0 < d)
    (hs : 1 - primeExponent X d < 3 / 7) : (x X / 2) ^ 572 < (d : ℝ) ^ 1001 := by
  have hlx : 0 < Real.log (x X) := Real.log_pos hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hx2 : (0 : ℝ) < x X / 2 := by positivity
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div (zero_lt_one.trans hx).ne' (by norm_num)]
  have h1 : 4 / 7 * Real.log (x X) < Real.log d := by
    have h := hs
    unfold primeExponent at h
    have h2 : 4 / 7 < Real.log d / Real.log (x X) := by linarith
    rwa [lt_div_iff₀ hlx] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  linarith

/-- The normalized eligible slice. -/
def sliceE (X d : ℕ) : ℝ := Real.log (x X) * rcE X d / (x X / 4)

lemma sliceE_nonneg (X d : ℕ) : 0 ≤ sliceE X d := by
  unfold sliceE
  have := rcE_nonneg X d
  have : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have : 0 ≤ x X := Nat.cast_nonneg X
  positivity

lemma sliceE_le_slice (X d : ℕ) : sliceE X d ≤ slice X d := by
  unfold sliceE slice
  have : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have : 0 ≤ x X := Nat.cast_nonneg X
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rcE_le_rc X d) (Real.log_natCast_nonneg X)) (by positivity)

lemma SliceBounds.C_nonneg {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) : 0 ≤ C := by
  have hX : X₀ ≤ X₀ := le_rfl
  have hx : 1 ≤ x X₀ := by
    unfold x
    exact_mod_cast (show 1 ≤ X₀ by have := hb.two_le; omega)
  have hL : 0 < L X₀ := by
    have := PowerSavingGap.one_le_L X₀
    linarith
  have h := hb.est X₀ hX 1 one_pos (by simpa using Real.one_le_rpow hx (by norm_num))
  have := (abs_nonneg _).trans h
  exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hL))

/-- The leafwise sandwich for the eligible slice: with `s_d = 1 - log d / log x`,
`gMinus δ s_d - C/L ≤ d · sliceE ≤ gPlus δ s_d + C/L` once `log x` is large against `1 / δ`. -/
lemma sliceE_bounds {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) {δ : ℝ} (hδ : 0 < δ) {X d : ℕ}
    (hX : X₀ ≤ X) (hlog : 4 / 7 * Real.log 4 ≤ δ * Real.log (x X)) (hd : 0 < d)
    (hdx : (d : ℝ) ≤ x X ^ (3 / 5 : ℝ)) :
    gMinus δ (1 - primeExponent X d) - C / L X ≤ d * sliceE X d ∧
    d * sliceE X d ≤ gPlus δ (1 - primeExponent X d) + C / L X := by
  have hx : 1 < x X := by
    unfold x
    exact_mod_cast (show 1 < X by have := hb.two_le; omega)
  have hL : 0 < L X := by
    have := PowerSavingGap.one_le_L X
    linarith
  have hCL : 0 ≤ C / L X := div_nonneg hb.C_nonneg hL.le
  have hs0 : 1 - primeExponent X d ∈ Set.Icc (2 / 5 : ℝ) 1 :=
    ⟨by linarith [(primeExponent_le_iff hx hd).mpr hdx],
      by linarith [primeExponent_nonneg hx hd]⟩
  have hest := hb.est X hX d hd hdx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hFs : clampWeight sr4F (1 - primeExponent X d) = sr4F (1 - primeExponent X d) :=
    clampWeight_eq hs0
  constructor
  · by_cases h : 3 / 7 + δ ≤ 1 - primeExponent X d
    · have hE : sliceE X d = slice X d := by
        unfold sliceE slice
        rw [rcE_eq_rc hd (elig_full hx hd hlog h)]
      rw [hE]
      have h1 := (abs_le.mp hest).1
      have h2 : gMinus δ (1 - primeExponent X d) ≤ sr4F (1 - primeExponent X d) := by
        rw [← hFs]
        exact gMinus_le_Ft hF0 δ _
      linarith
    · have h0 : gMinus δ (1 - primeExponent X d) = 0 := by
        have : ramp δ (1 - primeExponent X d - δ) = 0 :=
          ramp_of_le hδ (by linarith [not_le.mp h])
        simp [gMinus, this]
      have : 0 ≤ d * sliceE X d := mul_nonneg hd0.le (sliceE_nonneg X d)
      rw [h0]
      linarith
  · by_cases h : 3 / 7 ≤ 1 - primeExponent X d
    · have h1 := (abs_le.mp hest).2
      have h3 : d * sliceE X d ≤ d * slice X d :=
        mul_le_mul_of_nonneg_left (sliceE_le_slice X d) hd0.le
      have hg : gPlus δ (1 - primeExponent X d) = sr4F (1 - primeExponent X d) := by
        have : ramp δ (1 - primeExponent X d + δ) = 1 := ramp_of_ge hδ (by linarith)
        simp [gPlus, this, hFs]
      linarith
    · have hz : rcE X d = 0 := rcE_eq_zero hd (elig_none hx hd (not_le.mp h))
      have hE : sliceE X d = 0 := by
        unfold sliceE
        rw [hz]
        simp
      rw [hE]
      have := gPlus_nonneg hF0 δ (1 - primeExponent X d)
      linarith

/-! ### The mark term with cells relative to `X` -/

lemma pe_le_boxTop {X : ℕ} (hX : 1 < X) : ∀ l : List ℕ, (∀ p ∈ l, 0 < p) →
    primeExponent X l.prod ≤ (boxTop (l.map (sr4Cell X)) : ℝ) / 1001
  | [], _ => by simp [primeExponent, boxTop]
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl : ∀ q ∈ l, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hprod : 0 < l.prod := List.prod_pos hl
    rw [List.prod_cons, primeExponent_mul hp hprod, List.map_cons, boxTop_cons]
    have ih := pe_le_boxTop hX l hl
    have hcell := ((cell_eq_iff hX hp).mp rfl).2
    push_cast
    linarith

/-- A squarefree `d` whose cells (relative to `X`) form a mark box lies below `x ^ (3/5)`. -/
lemma small_of_marked {X d : ℕ} (hX : 1 < X) (hd : 0 < d)
    (hmem : d.primeFactorsList.map (sr4Cell X) ∈ sr4MarkBoxes) :
    (d : ℝ) ≤ x X ^ (3 / 5 : ℝ) := by
  have h := pe_le_boxTop hX d.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList hd.ne'] at h
  obtain ⟨-, -, -, htop, -⟩ := markBoxes_props hmem
  have htop' : (boxTop (d.primeFactorsList.map (sr4Cell X)) : ℝ) ≤ 574 := by
    unfold boxTop
    exact_mod_cast htop
  have hx : 1 < x X := by unfold x; exact_mod_cast hX
  apply (primeExponent_le_iff hx hd).mp
  linarith

lemma level_eventually : ∀ᶠ X : ℕ in atTop, x X ^ (3 / 5 : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by
  have hpow : Tendsto (fun X : ℕ => x X ^ (1 - 3 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hpow.eventually_ge_atTop 4, eventually_ge_atTop 2] with X hX hX2
  have hx2 : (2 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX2
  have hx0 : 0 < x X := by linarith
  have hsplit : x X = x X ^ (1 - 3 / 5 : ℝ) * x X ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hh : 0 < x X ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h1 : x X ^ (3 / 5 : ℝ) ≤ x X / 4 := by nlinarith
  have h2 : (X : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : X ≤ 2 * (X / 2) + 1)
  unfold x at h1 hx2 ⊢
  linarith

lemma sr4Num_ne_of_div {l : List ℕ} (h : (sr4Num l : ℝ) / 10000 ≠ 0) : sr4Num l ≠ 0 := by
  intro h0
  apply h
  simp [h0]

lemma phi_cases (z n : ℕ) : srPhi z n = 0 ∨ srPhi z n = 1 := by
  unfold srPhi
  split_ifs <;> simp

/-- The numerator over `10000` of a cell list. -/
def hcoef (l : List ℕ) : ℝ := (sr4Num l : ℝ) / 10000

/-- The main mark term with cells relative to `X`; the eligibility still refers to `n`. -/
def markX (X : ℕ) : ℝ := (1 / 10000) * (Real.log (x X) / (x X / 4)) *
  ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * numSum X n

lemma markX_eq (X : ℕ) : markX X = ∑ d ∈ (Icc 1 (X / 2)).filter Squarefree,
    hcoef (d.primeFactorsList.map (sr4Cell X)) * srPhi (sr2Z X sr4Theta) d * sliceE X d := by
  unfold markX numSum
  rw [divisor_swap_elig X Squarefree (fun d => (sr4Num (d.primeFactorsList.map (sr4Cell X)) : ℝ)),
    mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold sliceE hcoef
  ring

/-- The weighted sum over squarefree `d` of a leaf at `s_d = 1 - log d / log x`. -/
def Dsum (H' : List ℕ → ℝ) (g : ℝ → ℝ) (X : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (X / 2)).filter Squarefree,
    H' (d.primeFactorsList.map (sr4Cell X)) * srPhi (sr2Z X sr4Theta) d *
      (g (1 - primeExponent X d) / d)

/-- By the cell identity, `Dsum` is the sum over the mark boxes of the prime boxes. -/
lemma Dsum_tendsto {H' : List ℕ → ℝ}
    (hH' : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → H' l ≠ 0 → l ∈ sr4MarkBoxes)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (2 / 5) 1)) :
    Tendsto (Dsum H' g) atTop (𝓝 ((sr4MarkBoxes.map fun b =>
      H' b / sr3Sym b * sr4IntBox g b 1).sum)) := by
  have hmain : Tendsto (fun X : ℕ => (sr4MarkBoxes.map fun b =>
      H' b / sr3Sym b * sr4PrimeBox X g b [] 1).sum) atTop (𝓝 ((sr4MarkBoxes.map fun b =>
      H' b / sr3Sym b * sr4IntBox g b 1).sum)) :=
    tendsto_list_sum _ fun b hb' => (sr4_prime_harmonic_of.1 b hb' g hg).const_mul _
  refine hmain.congr' ?_
  filter_upwards [level_eventually, eventually_gt_atTop 1] with X hlevel hX1
  have hcell := cell_identity hX1 hlevel H' hH' (fun m => g (1 - primeExponent X m) / m)
  have hPB : ∀ b, sr4PrimeBox X g b [] 1 =
      tupleBox X (fun m => g (1 - primeExponent X m) / m) b [] 1 :=
    fun b => primeBox_eq_tupleBox_one X g b
  unfold Dsum
  rw [hcell]
  simp only [hPB]

/-- An abstract approximation criterion: for every `ε` there is a sequence `m` converging to `M`
within `B ≤ ε/4` of the target `T`, which approximates `u` within a sequence `bnd → B`. -/
lemma tendsto_of_approx {u : ℕ → ℝ} {T : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (m bnd : ℕ → ℝ) (M B : ℝ), Tendsto m atTop (𝓝 M) ∧
      Tendsto bnd atTop (𝓝 B) ∧ |M - T| ≤ B ∧ B ≤ ε / 4 ∧
      ∀ᶠ X : ℕ in atTop, |u X - m X| ≤ bnd X) :
    Tendsto u atTop (𝓝 T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, bnd, M, B, hm, hbnd, hMT, hB, hu⟩ := h ε hε
  have h1 : ∀ᶠ X in atTop, |m X - M| < ε / 4 := by
    have := Metric.tendsto_nhds.mp hm (ε / 4) (by positivity)
    simpa [Real.dist_eq] using this
  have h2 : ∀ᶠ X in atTop, bnd X < B + ε / 4 :=
    hbnd.eventually_lt_const (by linarith)
  filter_upwards [h1, h2, hu] with X h1 h2 h3
  rw [Real.dist_eq]
  have e : u X - T = (u X - m X) + (m X - M) + (M - T) := by ring
  rw [e]
  calc |(u X - m X) + (m X - M) + (M - T)|
      ≤ |(u X - m X) + (m X - M)| + |M - T| := abs_add_le _ _
    _ ≤ |u X - m X| + |m X - M| + |M - T| := by
        linarith [abs_add_le (u X - m X) (m X - M)]
    _ < ε := by linarith

/-- The sandwich for a finite sum of weighted leaves. -/
lemma sandwich_sum {α : Type*} (s : Finset α) (c ca p q t : α → ℝ) (hca : ∀ x, |c x| = ca x)
    (h : ∀ x ∈ s, q x ≤ t x ∧ t x ≤ p x) :
    |((∑ x ∈ s, c x * p x) + ∑ x ∈ s, c x * q x) / 2 - ∑ x ∈ s, c x * t x| ≤
      ((∑ x ∈ s, ca x * p x) - ∑ x ∈ s, ca x * q x) / 2 := by
  have e1 : ((∑ x ∈ s, c x * p x) + ∑ x ∈ s, c x * q x) / 2 - ∑ x ∈ s, c x * t x =
      ∑ x ∈ s, ((c x * p x + c x * q x) / 2 - c x * t x) := by
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
  have e2 : ((∑ x ∈ s, ca x * p x) - ∑ x ∈ s, ca x * q x) / 2 =
      ∑ x ∈ s, (ca x * p x - ca x * q x) / 2 := by
    rw [← sum_sub_distrib, sum_div]
  rw [e1, e2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  obtain ⟨hq, hp⟩ := h x hx
  have : (c x * p x + c x * q x) / 2 - c x * t x = c x * ((p x + q x) / 2 - t x) := by ring
  rw [this, abs_mul, hca x]
  have h2 : |(p x + q x) / 2 - t x| ≤ (p x - q x) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ca x * |(p x + q x) / 2 - t x| ≤ ca x * ((p x - q x) / 2) :=
        mul_le_mul_of_nonneg_left h2 (by rw [← hca x]; exact abs_nonneg _)
    _ = (ca x * p x - ca x * q x) / 2 := by ring

lemma term_bound' {A Φ sE gp gm dd C' : ℝ} (hd : 0 < dd) (hΦ : Φ = 0 ∨ Φ = 1)
    (h : A ≠ 0 → Φ = 1 → gm - C' ≤ dd * sE ∧ dd * sE ≤ gp + C') :
    |A * Φ * sE - (A * Φ * (gp / dd) + A * Φ * (gm / dd)) / 2| ≤
      (|A| * Φ * (gp / dd) - |A| * Φ * (gm / dd)) / 2 + C' * (|A| * Φ * (1 / dd)) := by
  rcases hΦ with rfl | rfl
  · simp
  · by_cases hA : A = 0
    · simp [hA]
    · obtain ⟨h1, h2⟩ := h hA rfl
      have hx : |dd * sE - (gp + gm) / 2| ≤ (gp - gm) / 2 + C' :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : A * 1 * sE - (A * 1 * (gp / dd) + A * 1 * (gm / dd)) / 2 =
          A * ((dd * sE - (gp + gm) / 2) / dd) := by
        field_simp
      rw [heq, abs_mul, abs_div, abs_of_pos hd]
      calc |A| * (|dd * sE - (gp + gm) / 2| / dd)
          ≤ |A| * (((gp - gm) / 2 + C') / dd) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hd.le) (abs_nonneg _)
        _ = (|A| * 1 * (gp / dd) - |A| * 1 * (gm / dd)) / 2 + C' * (|A| * 1 * (1 / dd)) := by
            field_simp

/-- The absolute value of the numerator over `10000`. -/
def hcoefAbs (l : List ℕ) : ℝ := |hcoef l|

lemma hcoef_supp {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (h : hcoef l ≠ 0) :
    l ∈ sr4MarkBoxes := mem_markBoxes_of_sr3Num hl (sr4Num_ne_of_div h)

lemma hcoefAbs_supp {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (h : hcoefAbs l ≠ 0) :
    l ∈ sr4MarkBoxes := hcoef_supp hl (abs_ne_zero.mp h)

lemma sum_comb {ι : Type*} (S : Finset ι) (t u v : ι → ℝ) :
    ∑ d ∈ S, t d - (∑ d ∈ S, u d + ∑ d ∈ S, v d) / 2 =
      ∑ d ∈ S, (t d - (u d + v d) / 2) := by
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib]

lemma sum_comb' {ι : Type*} (S : Finset ι) (a b e : ι → ℝ) (c : ℝ) :
    (∑ d ∈ S, a d - ∑ d ∈ S, b d) / 2 + c * ∑ d ∈ S, e d =
      ∑ d ∈ S, ((a d - b d) / 2 + c * e d) := by
  rw [← sum_sub_distrib, sum_div, mul_sum, ← sum_add_distrib]

/-- The mark term is within `Dsum |H| (gPlus - gMinus) / 2 + (C / L) · Dsum |H| 1` of the average
of the two continuous sandwiches. -/
lemma markX_approx {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) {δ : ℝ} (hδ : 0 < δ) {X : ℕ}
    (hX : X₀ ≤ X) (hlog : 4 / 7 * Real.log 4 ≤ δ * Real.log (x X)) :
    |markX X - (Dsum hcoef (gPlus δ) X + Dsum hcoef (gMinus δ) X) / 2| ≤
      (Dsum hcoefAbs (gPlus δ) X - Dsum hcoefAbs (gMinus δ) X) / 2 +
        C / L X * Dsum hcoefAbs (fun _ => 1) X := by
  have hX1 : 1 < X := by have := hb.two_le; omega
  rw [markX_eq]
  unfold Dsum
  rw [sum_comb, sum_comb']
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  exact term_bound' (A := hcoef (d.primeFactorsList.map (sr4Cell X)))
    (Φ := srPhi (sr2Z X sr4Theta) d) (sE := sliceE X d)
    (gp := gPlus δ (1 - primeExponent X d)) (gm := gMinus δ (1 - primeExponent X d))
    (dd := (d : ℝ)) (C' := C / L X) hd0' (phi_cases _ _) (fun hA _ =>
      sliceE_bounds hb hF0 hδ hX hlog hd0
        (small_of_marked hX1 hd0 (hcoef_supp (cells_sorted hX1 d) hA)))

lemma final_ineq {Q ε : ℝ} (hQ : 0 ≤ Q) (hε : 0 < ε) :
    7 * Q * (ε / (28 * (Q + 1))) ≤ ε / 4 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The limit of the main mark term: the box sum with the clipped leaf. -/
lemma markX_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) (hdelay : sr3_delay)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ sr4F s) :
    Tendsto markX atTop (𝓝 ((sr4MarkBoxes.map fun b =>
      (sr4Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) * sr4IntBox sr4Clip b 1).sum)) := by
  have hFb : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |sr4F s| ≤ F := hb.density
  have hFnn : 0 ≤ F := (abs_nonneg _).trans (hFb 1 ⟨by norm_num, le_rfl⟩)
  have hls : ∀ f : List ℕ → ℝ,
      (sr4MarkBoxes.map f).sum = ∑ b ∈ sr4MarkBoxes.toFinset, f b :=
    fun f => (List.sum_toFinset f markBoxes_nodup).symm
  have hmemBF : ∀ b ∈ sr4MarkBoxes.toFinset, b ∈ sr4MarkBoxes := fun b hb' =>
    List.mem_toFinset.mp hb'
  have hTeq : (sr4MarkBoxes.map fun b =>
      (sr4Num b : ℝ) / (10000 * (sr3Sym b : ℝ)) * sr4IntBox sr4Clip b 1).sum =
      ∑ b ∈ sr4MarkBoxes.toFinset, hcoef b / sr3Sym b * sr4IntBox sr4Clip b 1 := by
    rw [hls]
    refine sum_congr rfl fun b _ => ?_
    unfold hcoef
    rw [div_div]
  rw [hTeq]
  set Ssum : ℝ := ∑ b ∈ sr4MarkBoxes.toFinset, hcoefAbs b / sr3Sym b with hSsum
  have hSnn : 0 ≤ Ssum := sum_nonneg fun b _ => div_nonneg (abs_nonneg _) (sym_pos b).le
  have hQ : 0 ≤ F * Ssum := mul_nonneg hFnn hSnn
  apply tendsto_of_approx
  intro ε hε
  set δ : ℝ := ε / (28 * (F * Ssum + 1)) with hδdef
  have hq : 0 < F * Ssum + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hq)
  have hP := Dsum_tendsto (H' := hcoef) (fun l hl h => hcoef_supp hl h)
    (gPlus_continuous hdelay δ).continuousOn
  have hM := Dsum_tendsto (H' := hcoef) (fun l hl h => hcoef_supp hl h)
    (gMinus_continuous hdelay δ).continuousOn
  have hPa := Dsum_tendsto (H' := hcoefAbs) (fun l hl h => hcoefAbs_supp hl h)
    (gPlus_continuous hdelay δ).continuousOn
  have hMa := Dsum_tendsto (H' := hcoefAbs) (fun l hl h => hcoefAbs_supp hl h)
    (gMinus_continuous hdelay δ).continuousOn
  have h1 := Dsum_tendsto (H' := hcoefAbs) (fun l hl h => hcoefAbs_supp hl h)
    (g := fun _ => (1 : ℝ)) continuousOn_const
  rw [hls] at hP hM hPa hMa h1
  refine ⟨fun X => (Dsum hcoef (gPlus δ) X + Dsum hcoef (gMinus δ) X) / 2,
    fun X => (Dsum hcoefAbs (gPlus δ) X - Dsum hcoefAbs (gMinus δ) X) / 2 +
      C / L X * Dsum hcoefAbs (fun _ => 1) X,
    ((∑ b ∈ sr4MarkBoxes.toFinset, hcoef b / sr3Sym b * sr4IntBox (gPlus δ) b 1) +
      ∑ b ∈ sr4MarkBoxes.toFinset, hcoef b / sr3Sym b * sr4IntBox (gMinus δ) b 1) / 2,
    ((∑ b ∈ sr4MarkBoxes.toFinset, hcoefAbs b / sr3Sym b * sr4IntBox (gPlus δ) b 1) -
      ∑ b ∈ sr4MarkBoxes.toFinset, hcoefAbs b / sr3Sym b * sr4IntBox (gMinus δ) b 1) / 2,
    (hP.add hM).div_const 2, ?_, ?_, ?_, ?_⟩
  · have := ((hPa.sub hMa).div_const 2).add ((tendsto_C_div_L C).mul h1)
    rwa [zero_mul, add_zero] at this
  · have hsand := sandwich_sum sr4MarkBoxes.toFinset (fun b => hcoef b / sr3Sym b)
      (fun b => hcoefAbs b / sr3Sym b) (fun b => sr4IntBox (gPlus δ) b 1)
      (fun b => sr4IntBox (gMinus δ) b 1) (fun b => sr4IntBox sr4Clip b 1)
      (fun b => by
        unfold hcoefAbs
        rw [abs_div, abs_of_pos (sym_pos b)])
      (fun b hb' => by
        obtain ⟨h1, h2, -⟩ := intBox_sandwich hdelay hF0 hFb hδ (hmemBF b hb')
        exact ⟨h1, h2⟩)
    exact hsand
  · have hdiff : (∑ b ∈ sr4MarkBoxes.toFinset, hcoefAbs b / sr3Sym b * sr4IntBox (gPlus δ) b 1) -
        ∑ b ∈ sr4MarkBoxes.toFinset, hcoefAbs b / sr3Sym b * sr4IntBox (gMinus δ) b 1 ≤
        Ssum * (14 * F * δ) := by
      rw [← sum_sub_distrib, hSsum, sum_mul]
      refine sum_le_sum fun b hb' => ?_
      obtain ⟨-, -, h3⟩ := intBox_sandwich hdelay hF0 hFb hδ (hmemBF b hb')
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left h3 (div_nonneg (abs_nonneg _) (sym_pos b).le)
    have hfin : Ssum * (14 * F * δ) / 2 ≤ ε / 4 := by
      have e : Ssum * (14 * F * δ) / 2 = 7 * (F * Ssum) * δ := by ring
      rw [e, hδdef]
      exact final_ineq hQ hε
    linarith
  · have hlogev : ∀ᶠ X : ℕ in atTop, 4 / 7 * Real.log 4 ≤ δ * Real.log (x X) := by
      have hlogtop : Tendsto (fun X : ℕ => Real.log (x X)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      exact (hlogtop.const_mul_atTop hδ).eventually_ge_atTop _
    filter_upwards [hlogev, eventually_ge_atTop X₀] with X hlog hX
    exact markX_approx hb hF0 hδ hX hlog

end
end Goldbach.SieveRange4Mean
