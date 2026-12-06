import Goldbach.DoubleSieve4MeanAuxError

/-! # Double sieve 4, module M2m: box integrals of bounded measurable leaves and the eligibility ramps

Parameterized copy of `DoubleSieveMeanAuxLimit` (`300 → 641`, `40 → 83`, `13/30 → 279/641`, `15 → 16`).
The exact eligibility `d ^ 641 ≤ n ^ 362` is the level `s = 1 - Σ u ≥ 279/641`; the clipped leaf `ds4Clip`
jumps there, and is sandwiched between the continuous leaves `gMinus δ ≤ ds4Clip ≤ gPlus δ`
(ramps of width `δ` at `279/641`), whose box integrals differ by `O(δ)`. -/

namespace Goldbach.Ds4M2m

open Finset Filter MeasureTheory
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open scoped Classical Interval Topology

noncomputable section

/-! ### Box integrals of bounded measurable leaves -/

/-- Bounded measurable leaves give bounded measurable box integrals. -/
lemma intBox_meas_bdd {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ s, |g s| ≤ K) :
    ∀ bs : List ℕ, (∀ b ∈ bs, 1 ≤ b) →
      Measurable (ds4IntBox g bs) ∧ ∃ K' : ℝ, ∀ s, |ds4IntBox g bs s| ≤ K'
  | [], _ => ⟨hg, K, hK⟩
  | b :: bs, hb => by
    obtain ⟨hm, K', hK'⟩ := intBox_meas_bdd hg hK bs
      (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb b List.mem_cons_self
    have ha : (0 : ℝ) < (b : ℝ) / 641 := by positivity
    have hle : (b : ℝ) / 641 ≤ ((b : ℝ) + 1) / 641 := by linarith
    refine ⟨?_, K' / ((b : ℝ) / 641) * (((b : ℝ) + 1) / 641 - (b : ℝ) / 641), fun s => ?_⟩
    · have heq : ds4IntBox g (b :: bs) = fun s =>
          ∫ u in Set.Ioc ((b : ℝ) / 641) (((b : ℝ) + 1) / 641), ds4IntBox g bs (s - u) / u := by
        funext s
        rw [intBox_cons, intervalIntegral.integral_of_le hle]
      rw [heq]
      have hmeas : Measurable (fun p : ℝ × ℝ => ds4IntBox g bs (p.1 - p.2) / p.2) :=
        (hm.comp (measurable_fst.sub measurable_snd)).div measurable_snd
      exact (hmeas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc ((b : ℝ) / 641) (((b : ℝ) + 1) / 641)))).measurable
    · rw [intBox_cons]
      have key := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (b : ℝ) / 641) (b := ((b : ℝ) + 1) / 641) (C := K' / ((b : ℝ) / 641))
        (f := fun u => ds4IntBox g bs (s - u) / u) (fun u hu => by
          rw [Set.uIoc_of_le hle] at hu
          have hu0 : 0 < u := ha.trans hu.1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0]
          exact div_le_div₀ ((abs_nonneg _).trans (hK' (s - u))) (hK' (s - u)) ha hu.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at key
      exact key

/-- Integrability of the inner leaf integrand of a bounded measurable weight. -/
lemma intBox_integrable {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ s, |g s| ≤ K)
    {b : ℕ} (hb : 1 ≤ b) {bs : List ℕ} (hbs : ∀ c ∈ bs, 1 ≤ c) (s : ℝ) :
    IntervalIntegrable (fun u => ds4IntBox g bs (s - u) / u) volume
      ((b : ℝ) / 641) (((b : ℝ) + 1) / 641) := by
  obtain ⟨hm, K', hK'⟩ := intBox_meas_bdd hg hK bs hbs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha : (0 : ℝ) < (b : ℝ) / 641 := by positivity
  have hle : (b : ℝ) / 641 ≤ ((b : ℝ) + 1) / 641 := by linarith
  have hmeas : Measurable (fun u : ℝ => ds4IntBox g bs (s - u) / u) :=
    (hm.comp (measurable_const.sub measurable_id)).div measurable_id
  refine (intervalIntegrable_const (c := K' / ((b : ℝ) / 641))).mono_fun'
    hmeas.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Set.uIoc_of_le hle] at hu
  have hu0 : 0 < u := ha.trans hu.1
  show ‖ds4IntBox g bs (s - u) / u‖ ≤ K' / ((b : ℝ) / 641)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0]
  exact div_le_div₀ ((abs_nonneg _).trans (hK' (s - u))) (hK' (s - u)) ha hu.1.le

/-- Monotonicity of the box integral in a bounded measurable leaf. -/
lemma intBox_mono {g₁ g₂ : ℝ → ℝ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) {K₁ K₂ : ℝ}
    (hK₁ : ∀ s, |g₁ s| ≤ K₁) (hK₂ : ∀ s, |g₂ s| ≤ K₂) (hle : ∀ s, g₁ s ≤ g₂ s) :
    ∀ (bs : List ℕ), (∀ b ∈ bs, 1 ≤ b) → ∀ s, ds4IntBox g₁ bs s ≤ ds4IntBox g₂ bs s
  | [], _, s => hle s
  | b :: bs, hb, s => by
    have hbs : ∀ c ∈ bs, 1 ≤ c := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hb0 := hb b List.mem_cons_self
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have ha : (0 : ℝ) < (b : ℝ) / 641 := by positivity
    have hab : (b : ℝ) / 641 ≤ ((b : ℝ) + 1) / 641 := by linarith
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
      ∀ s, ds4IntBox g₁ bs s - ds4IntBox g₂ bs s ≤ ds4IntBox g₃ bs s
  | [], _, s => hle s
  | b :: bs, hb, s => by
    have hbs : ∀ c ∈ bs, 1 ≤ c := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    have hb0 := hb b List.mem_cons_self
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have ha : (0 : ℝ) < (b : ℝ) / 641 := by positivity
    have hab : (b : ℝ) / 641 ≤ ((b : ℝ) + 1) / 641 := by linarith
    rw [intBox_cons, intBox_cons, intBox_cons, ← intervalIntegral.integral_sub
      (intBox_integrable h₁ hK₁ hb0 hbs s) (intBox_integrable h₂ hK₂ hb0 hbs s)]
    refine intervalIntegral.integral_mono_on hab
      ((intBox_integrable h₁ hK₁ hb0 hbs s).sub (intBox_integrable h₂ hK₂ hb0 hbs s))
      (intBox_integrable h₃ hK₃ hb0 hbs s) fun u hu => ?_
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (intBox_sub_le h₁ h₂ h₃ hK₁ hK₂ hK₃ hle bs hbs (s - u)) (ha.trans_le hu.1).le

/-! ### The ramps at the eligibility threshold `279/641`

`279/641 = 1 - 362/641` is the value of `s = 1 - Σ u` at which the mark of cell sum `Σ u = 362/641`
stops being eligible. -/

/-- A continuous ramp, `0` for `s ≤ 279/641` and `1` for `s ≥ 279/641 + δ`. -/
def ramp (δ s : ℝ) : ℝ := max 0 (min 1 ((s - 279 / 641) / δ))

lemma ramp_continuous (δ : ℝ) : Continuous (ramp δ) := by
  unfold ramp
  fun_prop

lemma ramp_nonneg (δ s : ℝ) : 0 ≤ ramp δ s := le_max_left _ _

lemma ramp_le_one (δ s : ℝ) : ramp δ s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (ramp δ) := fun s t hst =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hδ.le))

lemma ramp_of_le {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (h : s ≤ 279 / 641) : ramp δ s = 0 := by
  unfold ramp
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma ramp_of_ge {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (h : 279 / 641 + δ ≤ s) : ramp δ s = 1 := by
  unfold ramp
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ hδ]
  linarith

/-- The upper and lower leaves, continuous in `s`. -/
def gPlus (δ s : ℝ) : ℝ := clampWeight ds4F s * ramp δ (s + δ)

def gMinus (δ s : ℝ) : ℝ := clampWeight ds4F s * ramp δ (s - δ)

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
    gPlus δ s - gMinus δ s = clampWeight ds4F s * bump δ s := by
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
lemma Ft_continuous (hdelay : ds_delay) : Continuous (clampWeight ds4F) :=
  clampWeight_continuous (density_continuous hdelay)

lemma Ft_nonneg (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) (s : ℝ) :
    0 ≤ clampWeight ds4F s :=
  hF _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma Ft_le {F : ℝ} (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |ds4F s| ≤ F) (s : ℝ) :
    |clampWeight ds4F s| ≤ F :=
  hF _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma gPlus_continuous (hdelay : ds_delay) (δ : ℝ) : Continuous (gPlus δ) :=
  (Ft_continuous hdelay).mul
    ((ramp_continuous δ).comp (continuous_id.add continuous_const))

lemma gMinus_continuous (hdelay : ds_delay) (δ : ℝ) : Continuous (gMinus δ) :=
  (Ft_continuous hdelay).mul
    ((ramp_continuous δ).comp (continuous_id.sub continuous_const))

lemma gPlus_nonneg (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) (δ s : ℝ) :
    0 ≤ gPlus δ s := mul_nonneg (Ft_nonneg hF s) (ramp_nonneg _ _)

lemma gMinus_nonneg (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) (δ s : ℝ) :
    0 ≤ gMinus δ s := mul_nonneg (Ft_nonneg hF s) (ramp_nonneg _ _)

lemma gPlus_le_Ft (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) (δ s : ℝ) :
    gPlus δ s ≤ clampWeight ds4F s := mul_le_of_le_one_right (Ft_nonneg hF s) (ramp_le_one _ _)

lemma gMinus_le_Ft (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) (δ s : ℝ) :
    gMinus δ s ≤ clampWeight ds4F s := mul_le_of_le_one_right (Ft_nonneg hF s) (ramp_le_one _ _)

lemma abs_gPlus_le {F : ℝ} (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s)
    (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |ds4F s| ≤ F) (δ s : ℝ) : |gPlus δ s| ≤ F := by
  rw [abs_of_nonneg (gPlus_nonneg hF0 δ s)]
  exact (gPlus_le_Ft hF0 δ s).trans ((le_abs_self _).trans (Ft_le hF s))

lemma abs_gMinus_le {F : ℝ} (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s)
    (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |ds4F s| ≤ F) (δ s : ℝ) : |gMinus δ s| ≤ F := by
  rw [abs_of_nonneg (gMinus_nonneg hF0 δ s)]
  exact (gMinus_le_Ft hF0 δ s).trans ((le_abs_self _).trans (Ft_le hF s))

/-- The leaf of the limit, with the density replaced by its clamped extension. -/
def clipT (s : ℝ) : ℝ := if 279 / 641 ≤ s then clampWeight ds4F s else 0

lemma clipT_measurable (hdelay : ds_delay) : Measurable clipT :=
  Measurable.ite (measurableSet_Ici (a := (279 / 641 : ℝ))) (Ft_continuous hdelay).measurable
    measurable_const

lemma abs_clipT_le {F : ℝ} (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |ds4F s| ≤ F) (s : ℝ) :
    |clipT s| ≤ F := by
  unfold clipT
  split_ifs
  · exact Ft_le hF s
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hF (1 : ℝ) ⟨by norm_num, le_rfl⟩)

lemma gMinus_le_clipT (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) : gMinus δ s ≤ clipT s := by
  unfold clipT
  split_ifs with h
  · exact gMinus_le_Ft hF δ s
  · have : ramp δ (s - δ) = 0 := ramp_of_le hδ (by linarith [not_le.mp h])
    simp [gMinus, this]

lemma clipT_le_gPlus (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) : clipT s ≤ gPlus δ s := by
  unfold clipT
  split_ifs with h
  · have : ramp δ (s + δ) = 1 := ramp_of_ge hδ (by linarith)
    simp [gPlus, this]
  · exact gPlus_nonneg hF δ s

lemma intBox_clip_eq {b : List ℕ} (hb : b ∈ ds4MarkBoxes) :
    ds4IntBox ds4Clip b 1 = ds4IntBox clipT b 1 :=
  intBox_congr b 1 fun v hv => by
    have hv' := box_range hb hv
    simp only [ds4Clip, clipT, clampWeight_eq hv']

/-! ### The width of the transition zone -/

lemma bump_leaf_measurable (δ K : ℝ) : Measurable (fun t => K * bump δ t) :=
  (continuous_const.mul (bump_continuous δ)).measurable

lemma bump_leaf_bound {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    |K * bump δ t| ≤ K := by
  rw [abs_of_nonneg (mul_nonneg hK (bump_nonneg hδ t))]
  exact mul_le_of_le_one_right hK (bump_le_one δ t)

/-- A leaf `K * bump δ` has box integral at most `16 K δ` on every nonempty box with cells
`≥ 83` (so `1 / u ≤ 8`, as `83/641 > 1/8`): the innermost integral is at most `8 · 2 δ`, and each further
level multiplies by at most `8 / 641 ≤ 1`. -/
lemma intBox_bump_le {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ (bs : List ℕ) (b : ℕ), (∀ c ∈ b :: bs, 83 ≤ c) →
      ∀ s, ds4IntBox (fun t => K * bump δ t) (b :: bs) s ≤ 16 * K * δ
  | [], b, hb, s => by
    have hbn : 83 ≤ b := hb b List.mem_cons_self
    have hb40 : (83 : ℝ) ≤ b := by exact_mod_cast hbn
    have hab : (b : ℝ) / 641 ≤ ((b : ℝ) + 1) / 641 := by linarith
    have ha : (1 : ℝ) / 8 ≤ (b : ℝ) / 641 := by linarith
    have hint : IntervalIntegrable (fun u => K * bump δ (s - u) / u) volume
        ((b : ℝ) / 641) (((b : ℝ) + 1) / 641) :=
      intBox_integrable (bump_leaf_measurable δ K) (bump_leaf_bound hδ hK)
        (by omega : 1 ≤ b) (bs := []) (fun c hc => by simp at hc) s
    rw [intBox_cons]
    calc (∫ u in (b : ℝ) / 641..((b : ℝ) + 1) / 641,
          ds4IntBox (fun t => K * bump δ t) [] (s - u) / u)
        ≤ ∫ u in (b : ℝ) / 641..((b : ℝ) + 1) / 641, 8 * K * bump δ (s - u) := by
          refine intervalIntegral.integral_mono_on hab hint
            (((continuous_const.mul ((bump_continuous δ).comp
              (continuous_const.sub continuous_id)))).intervalIntegrable _ _) fun u hu => ?_
          have hu0 : (1 : ℝ) / 8 ≤ u := ha.trans hu.1
          have hb0 : 0 ≤ K * bump δ (s - u) := mul_nonneg hK (bump_nonneg hδ _)
          show K * bump δ (s - u) / u ≤ 8 * K * bump δ (s - u)
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hu0)]
      _ = 8 * K * ∫ u in (b : ℝ) / 641..((b : ℝ) + 1) / 641, bump δ (s - u) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 8 * K * (2 * δ) :=
          mul_le_mul_of_nonneg_left (bump_integral_le hδ s _ _) (by positivity)
      _ = 16 * K * δ := by ring
  | c :: cs, b, hb, s => by
    have hbn : 83 ≤ b := hb b List.mem_cons_self
    have hb40 : (83 : ℝ) ≤ b := by exact_mod_cast hbn
    have hab : (b : ℝ) / 641 ≤ ((b : ℝ) + 1) / 641 := by linarith
    have ha : (1 : ℝ) / 8 ≤ (b : ℝ) / 641 := by linarith
    have ih := intBox_bump_le hδ hK cs c (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hint := intBox_integrable (bump_leaf_measurable δ K) (bump_leaf_bound hδ hK)
      (by omega : 1 ≤ b) (bs := c :: cs) (fun x hx => by
        have := hb x (List.mem_cons_of_mem _ hx)
        omega) s
    rw [intBox_cons]
    calc (∫ u in (b : ℝ) / 641..((b : ℝ) + 1) / 641,
          ds4IntBox (fun t => K * bump δ t) (c :: cs) (s - u) / u)
        ≤ ∫ _u in (b : ℝ) / 641..((b : ℝ) + 1) / 641, 8 * (16 * K * δ) := by
          refine intervalIntegral.integral_mono_on hab hint
            intervalIntegrable_const fun u hu => ?_
          have hu0 : (1 : ℝ) / 8 ≤ u := ha.trans hu.1
          have hM : 0 ≤ 16 * K * δ := by positivity
          calc ds4IntBox (fun t => K * bump δ t) (c :: cs) (s - u) / u
              ≤ 16 * K * δ / u := div_le_div_of_nonneg_right (ih _) (by linarith)
            _ ≤ 8 * (16 * K * δ) := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith [mul_nonneg hM (sub_nonneg.mpr hu0)]
      _ = 8 * (16 * K * δ) * (1 / 641) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ 16 * K * δ := by
          have hM : 0 ≤ 16 * K * δ := by positivity
          nlinarith

/-- The sandwich of a mark box: the box integrals of the two continuous leaves enclose the
clipped one, and their difference is at most `16 F δ`. -/
lemma intBox_sandwich (hdelay : ds_delay) (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ ds4F s)
    {F : ℝ} (hF : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |ds4F s| ≤ F) {δ : ℝ} (hδ : 0 < δ)
    {b : List ℕ} (hb : b ∈ ds4MarkBoxes) :
    ds4IntBox (gMinus δ) b 1 ≤ ds4IntBox ds4Clip b 1 ∧
    ds4IntBox ds4Clip b 1 ≤ ds4IntBox (gPlus δ) b 1 ∧
    ds4IntBox (gPlus δ) b 1 - ds4IntBox (gMinus δ) b 1 ≤ 16 * F * δ := by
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

end

end Goldbach.Ds4M2m
