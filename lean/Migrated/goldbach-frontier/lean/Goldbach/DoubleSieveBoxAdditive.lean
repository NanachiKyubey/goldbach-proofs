import Goldbach.DoubleSieveBoxFourier

/-!
# Double sieve, module B, stage 4: from multiplicative to additive windows

For a bounded measurable `W : ℝ → ℂ` (the distribution function of a complex measure):

* `saffari_vaughan`: `∫_Y^{2Y} |W(x+h) - W(x)|² dx ≤ 8 (2Y+h)/Y · sup_v ∫_Y^{2Y+h} |W(x(1+v)) - W(x)|² dx`,
  the supremum over `0 < v ≤ 2h/Y`. The proof uses the common right endpoint
  `z ∈ [x+h, x+2h]`: `h |W(x+h) - W(x)|² ≤ 2 ∫ |W(z) - W(x)|² dz + 2 ∫ |W(z) - W(x+h)|² dz`, then
  `z = x(1+v)` and Tonelli.
* `mult_window_le`: `∫_Y^U |W(x(1+v)) - W(x)|² dx ≤ U ∫ |win (W ∘ exp) (log (1+v))|²` (`x = e^y`).
* `sum_windows_le`: integer windows from real ones.
* `window_pipeline`: the three steps together.
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp [Set.uIoc])
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC x)

theorem measurable_param_integral {G : ℝ → ℝ → ℝ} (hG : Measurable (Function.uncurry G))
    {a b : ℝ} (hab : a ≤ b) : Measurable fun x => ∫ v in a..b, G x v := by
  simp only [intervalIntegral.integral_of_le hab]
  exact (hG.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Ioc a b))).measurable

theorem norm_sub_sq_le (p r : ℂ) : ‖p - r‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖r‖ ^ 2 := by
  have h := norm_sub_le p r
  have h0 := norm_nonneg (p - r)
  nlinarith [sq_nonneg (‖p‖ - ‖r‖), norm_nonneg p, norm_nonneg r]

section sv

variable {W : ℝ → ℂ} {M₀ : ℝ}

theorem sq_bound (hM : ∀ x, ‖W x‖ ≤ M₀) (z x : ℝ) : ‖W z - W x‖ ^ 2 ≤ (2 * M₀) ^ 2 := by
  have h1 : ‖W z - W x‖ ≤ 2 * M₀ := by
    calc ‖W z - W x‖ ≤ ‖W z‖ + ‖W x‖ := norm_sub_le _ _
      _ ≤ 2 * M₀ := by linarith [hM z, hM x]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Energy of the additive window `(x, x + u]`. -/
def Fadd (W : ℝ → ℂ) (x u : ℝ) : ℝ := ‖W (x + u) - W x‖ ^ 2

/-- Energy of the multiplicative window `(x, x (1 + v)]`. -/
def Gmul (W : ℝ → ℂ) (x v : ℝ) : ℝ := ‖W (x * (1 + v)) - W x‖ ^ 2

theorem Fadd_nonneg (W : ℝ → ℂ) (x u : ℝ) : 0 ≤ Fadd W x u := by unfold Fadd; positivity

theorem Gmul_nonneg (W : ℝ → ℂ) (x v : ℝ) : 0 ≤ Gmul W x v := by unfold Gmul; positivity

theorem Fadd_le (hM : ∀ x, ‖W x‖ ≤ M₀) (x u : ℝ) : Fadd W x u ≤ (2 * M₀) ^ 2 := sq_bound hM _ _

theorem Gmul_le (hM : ∀ x, ‖W x‖ ≤ M₀) (x v : ℝ) : Gmul W x v ≤ (2 * M₀) ^ 2 := sq_bound hM _ _

theorem measurable_Fadd (hW : Measurable W) : Measurable (Function.uncurry (Fadd W)) :=
  (((hW.comp (measurable_fst.add measurable_snd)).sub (hW.comp measurable_fst)).norm).pow_const 2

theorem measurable_Gmul (hW : Measurable W) : Measurable (Function.uncurry (Gmul W)) :=
  (((hW.comp (measurable_fst.mul (measurable_const.add measurable_snd))).sub
    (hW.comp measurable_fst)).norm).pow_const 2

private theorem measurable_window_length {G : ℝ → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) (x : ℝ) : Measurable (G x) := by
  have hpair : Measurable (fun u : ℝ => (x, u)) :=
    (measurable_const : Measurable (fun _ : ℝ => x)).prodMk
      (measurable_id : Measurable (fun u : ℝ => u))
  have hcomp := hG.comp hpair
  exact hcomp

theorem Fadd_intervalIntegrable (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) (x a b : ℝ) :
    IntervalIntegrable (Fadd W x) volume a b := by
  have hmeas := measurable_window_length (G := Fadd W) (measurable_Fadd hW) x
  have hbound (u : ℝ) : |Fadd W x u| ≤ (2 * M₀) ^ 2 := by
    rw [abs_of_nonneg (Fadd_nonneg W x u)]
    exact Fadd_le hM x u
  have hint := intervalIntegrable_of_bdd (f := Fadd W x) (C := (2 * M₀) ^ 2) hmeas hbound a b
  exact hint

theorem Gmul_intervalIntegrable (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) (x a b : ℝ) :
    IntervalIntegrable (Gmul W x) volume a b := by
  have hmeas := measurable_window_length (G := Gmul W) (measurable_Gmul hW) x
  have hbound (u : ℝ) : |Gmul W x u| ≤ (2 * M₀) ^ 2 := by
    rw [abs_of_nonneg (Gmul_nonneg W x u)]
    exact Gmul_le hM x u
  have hint := intervalIntegrable_of_bdd (f := Gmul W x) (C := (2 * M₀) ^ 2) hmeas hbound a b
  exact hint

/-- The integral of the additive window energy over lengths `u ∈ [0, 2h]`. -/
def Jadd (W : ℝ → ℂ) (h x : ℝ) : ℝ := ∫ u in (0 : ℝ)..(2 * h), Fadd W x u

/-- The integral of the multiplicative window energy over ratios `v ∈ [0, w]`. -/
def Kmul (W : ℝ → ℂ) (w x : ℝ) : ℝ := ∫ v in (0 : ℝ)..w, Gmul W x v

theorem Jadd_nonneg (W : ℝ → ℂ) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ Jadd W h x :=
  intervalIntegral.integral_nonneg (by linarith) fun u _ => Fadd_nonneg W x u

theorem Kmul_nonneg (W : ℝ → ℂ) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : 0 ≤ Kmul W w x :=
  intervalIntegral.integral_nonneg hw fun u _ => Gmul_nonneg W x u

theorem Jadd_le (hM : ∀ x, ‖W x‖ ≤ M₀) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    Jadd W h x ≤ (2 * M₀) ^ 2 * (2 * h) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * h)
    (C := (2 * M₀) ^ 2) (f := Fadd W x) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Fadd_nonneg W x u)]; exact Fadd_le hM x u)
  rw [sub_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * h), Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans h1

theorem Kmul_le (hM : ∀ x, ‖W x‖ ≤ M₀) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    Kmul W w x ≤ (2 * M₀) ^ 2 * w := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := w)
    (C := (2 * M₀) ^ 2) (f := Gmul W x) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Gmul_nonneg W x u)]; exact Gmul_le hM x u)
  rw [sub_zero, abs_of_nonneg hw, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans h1

theorem Jadd_intervalIntegrable (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {h : ℝ}
    (hh : 0 ≤ h) (a b : ℝ) : IntervalIntegrable (Jadd W h) volume a b :=
  intervalIntegrable_of_bdd (f := Jadd W h)
    (measurable_param_integral (measurable_Fadd hW) (by linarith))
    (fun x => by rw [abs_of_nonneg (Jadd_nonneg W hh x)]; exact Jadd_le hM hh x) a b

theorem Kmul_intervalIntegrable (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {w : ℝ}
    (hw : 0 ≤ w) (a b : ℝ) : IntervalIntegrable (Kmul W w) volume a b :=
  intervalIntegrable_of_bdd (f := Kmul W w)
    (measurable_param_integral (measurable_Gmul hW) hw)
    (fun x => by rw [abs_of_nonneg (Kmul_nonneg W hw x)]; exact Kmul_le hM hw x) a b

/-- Step (a): a window of length `h` against the windows with a common right endpoint. -/
theorem sv_stepA (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    h * Fadd W x h ≤ 2 * Jadd W h x + 2 * Jadd W h (x + h) := by
  have p1 : ∀ u ∈ Set.Icc h (2 * h),
      Fadd W x h ≤ 2 * Fadd W x u + 2 * Fadd W (x + h) (u - h) := by
    intro u _
    unfold Fadd
    have e1 : x + h + (u - h) = x + u := by ring
    rw [e1]
    have e2 : W (x + h) - W x = (W (x + u) - W x) - (W (x + u) - W (x + h)) := by ring
    rw [e2]
    exact norm_sub_sq_le _ _
  have hsh : IntervalIntegrable (fun u => Fadd W (x + h) (u - h)) volume h (2 * h) :=
    intervalIntegrable_of_bdd (f := fun u => Fadd W (x + h) (u - h))
      (((measurable_Fadd hW).comp (measurable_const.prodMk measurable_id)).comp
        (measurable_id.sub_const h))
      (fun u => by rw [abs_of_nonneg (Fadd_nonneg W _ _)]; exact Fadd_le hM _ _) _ _
  have hFi := Fadd_intervalIntegrable hW hM x h (2 * h)
  have i1 : (∫ _u in h..(2 * h), Fadd W x h) = h * Fadd W x h := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have i2 : (∫ u in h..(2 * h), (2 * Fadd W x u + 2 * Fadd W (x + h) (u - h))) =
      2 * (∫ u in h..(2 * h), Fadd W x u) + 2 * (∫ u in (0 : ℝ)..h, Fadd W (x + h) u) := by
    rw [intervalIntegral.integral_add (hFi.const_mul 2) (hsh.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u => Fadd W (x + h) u) h]
    have e3 : h - h = 0 := sub_self h
    have e4 : 2 * h - h = h := by ring
    rw [e3, e4]
  have i3 : (∫ u in h..(2 * h), Fadd W x u) ≤ Jadd W h x :=
    intervalIntegral.integral_mono_interval hh.le (by linarith) le_rfl
      (Filter.Eventually.of_forall fun u => Fadd_nonneg W x u)
      (Fadd_intervalIntegrable hW hM x _ _)
  have i4 : (∫ u in (0 : ℝ)..h, Fadd W (x + h) u) ≤ Jadd W h (x + h) :=
    intervalIntegral.integral_mono_interval le_rfl hh.le (by linarith)
      (Filter.Eventually.of_forall fun u => Fadd_nonneg W _ u)
      (Fadd_intervalIntegrable hW hM _ _ _)
  have i5 : (∫ _u in h..(2 * h), Fadd W x h) ≤
      ∫ u in h..(2 * h), (2 * Fadd W x u + 2 * Fadd W (x + h) (u - h)) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hFi.const_mul 2).add (hsh.const_mul 2)) p1
  rw [i1, i2] at i5
  linarith

/-- Step (c): the substitution `z = x (1 + v)`. -/
theorem sv_stepC (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {Y h x : ℝ} (hY : 0 < Y)
    (hh : 0 < h) (hx : Y ≤ x) : Jadd W h x ≤ x * Kmul W (2 * h / Y) x := by
  have hx0 : 0 < x := hY.trans_le hx
  have e1 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 2 * h)
    (fun z => ‖W z - W x‖ ^ 2) x
  have e2 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 2 * h / x)
    (fun z => ‖W z - W x‖ ^ 2) hx0.ne' x
  have e3 : x * 0 + x = x + 0 := by ring
  have e4 : x * (2 * h / x) + x = x + 2 * h := by
    field_simp
    ring
  rw [e3, e4, smul_eq_mul] at e2
  have c1 : Jadd W h x = x * ∫ v in (0 : ℝ)..(2 * h / x), Gmul W x v := by
    have e5 : (fun v => Gmul W x v) = fun v => ‖W (x * v + x) - W x‖ ^ 2 := by
      funext v
      unfold Gmul
      rw [show x * (1 + v) = x * v + x by ring]
    rw [e5, e2, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul, ← e1]
    rfl
  have c2 : (∫ v in (0 : ℝ)..(2 * h / x), Gmul W x v) ≤ Kmul W (2 * h / Y) x :=
    intervalIntegral.integral_mono_interval le_rfl (by positivity)
      (div_le_div_of_nonneg_left (by linarith) hY hx)
      (Filter.Eventually.of_forall fun v => Gmul_nonneg W x v)
      (Gmul_intervalIntegrable hW hM x _ _)
  rw [c1]
  exact mul_le_mul_of_nonneg_left c2 hx0.le

/-- Step (e): Tonelli on the rectangle. -/
theorem sv_stepE (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {Y U w Bnd : ℝ} (hYU : Y ≤ U)
    (hw : 0 ≤ w)
    (hB : ∀ v ∈ Set.Ioc 0 w, (∫ x in Y..U, Gmul W x v) ≤ Bnd) :
    (∫ x in Y..U, Kmul W w x) ≤ Bnd * w := by
  unfold Kmul
  rw [intervalIntegral.integral_of_le hYU]
  simp only [intervalIntegral.integral_of_le hw]
  have hint : Integrable (Function.uncurry (Gmul W))
      ((volume.restrict (Set.Ioc Y U)).prod (volume.restrict (Set.Ioc 0 w))) :=
    Integrable.of_bound (measurable_Gmul hW).aestronglyMeasurable ((2 * M₀) ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact (abs_of_nonneg (Gmul_nonneg W z.1 z.2)).le.trans (Gmul_le hM z.1 z.2))
  rw [integral_integral_swap hint]
  have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 w)
    (C := Bnd) (f := fun v => ∫ x in Set.Ioc Y U, Gmul W x v) (by simp)
    (fun v hv => by
      have h1 := hB v hv
      rw [intervalIntegral.integral_of_le hYU] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => Gmul_nonneg W x v)]
      exact h1)
  rw [Real.volume_real_Ioc_of_le hw, sub_zero, Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

private theorem Fadd_fixed_intervalIntegrable (hW : Measurable W)
    (hM : ∀ x, ‖W x‖ ≤ M₀) (h a b : ℝ) :
    IntervalIntegrable (fun x => Fadd W x h) volume a b := by
  have hpair : Measurable (fun x : ℝ => (x, h)) :=
    (measurable_id : Measurable (fun x : ℝ => x)).prodMk
      (measurable_const : Measurable (fun _ : ℝ => h))
  have hmeas := (measurable_Fadd hW).comp hpair
  have hbound (x : ℝ) : |Fadd W x h| ≤ (2 * M₀) ^ 2 := by
    rw [abs_of_nonneg (Fadd_nonneg W x h)]
    exact Fadd_le hM x h
  have hint := intervalIntegrable_of_bdd (f := fun x => Fadd W x h) (C := (2 * M₀) ^ 2)
    hmeas hbound a b
  exact hint

private theorem Jadd_add_right_intervalIntegrable (hW : Measurable W)
    (hM : ∀ x, ‖W x‖ ≤ M₀) {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    IntervalIntegrable (fun x => Jadd W h (x + h)) volume a b := by
  have hEnd : (0 : ℝ) ≤ 2 * h := by linarith
  have hmeas := measurable_param_integral (G := Fadd W) (measurable_Fadd hW) hEnd
  have hJ : Measurable (Jadd W h) := hmeas
  have hshift : Measurable (fun x : ℝ => x + h) := measurable_id.add_const h
  have hmeasShift := hJ.comp hshift
  have hbound (x : ℝ) : |Jadd W h (x + h)| ≤ (2 * M₀) ^ 2 * (2 * h) := by
    rw [abs_of_nonneg (Jadd_nonneg W hh (x + h))]
    exact Jadd_le hM hh (x + h)
  have hint := intervalIntegrable_of_bdd (f := fun x => Jadd W h (x + h))
    (C := (2 * M₀) ^ 2 * (2 * h)) hmeasShift hbound a b
  exact hint

/-- Step (b): integrate step (a) in `x` and enlarge the integration intervals. -/
private theorem sv_stepB (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀)
    {Y h : ℝ} (hY : 0 < Y) (hh : 0 < h) :
    h * (∫ x in Y..(2 * Y), Fadd W x h) ≤
      4 * (∫ x in Y..(2 * Y + h), Jadd W h x) := by
  have hY2 : Y ≤ 2 * Y := by linarith
  have hF := Fadd_fixed_intervalIntegrable hW hM h Y (2 * Y)
  have hJ := Jadd_intervalIntegrable hW hM hh.le Y (2 * Y)
  have hJsh := Jadd_add_right_intervalIntegrable hW hM hh.le Y (2 * Y)
  have hJ₂ := hJ.const_mul (2 : ℝ)
  have hJsh₂ := hJsh.const_mul (2 : ℝ)
  have hpt (x : ℝ) (_hx : x ∈ Set.Icc Y (2 * Y)) :
      h * Fadd W x h ≤ 2 * Jadd W h x + 2 * Jadd W h (x + h) := sv_stepA hW hM hh x
  have b1 := intervalIntegral.integral_mono_on hY2 (hF.const_mul h) (hJ₂.add hJsh₂) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hJ₂ hJsh₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (Jadd W h) h] at b1
  have hJU := Jadd_intervalIntegrable hW hM hh.le Y (2 * Y + h)
  have hJ0 := Jadd_nonneg W hh.le
  have hY2U : 2 * Y ≤ 2 * Y + h := by linarith
  have hYL : Y ≤ Y + h := by linarith
  have hLU : Y + h ≤ 2 * Y + h := by linarith
  have b2 := intervalIntegral.integral_mono_interval (le_rfl : Y ≤ Y) hY2 hY2U
    (Filter.Eventually.of_forall hJ0) hJU
  have b3 := intervalIntegral.integral_mono_interval hYL hLU (le_rfl : 2 * Y + h ≤ 2 * Y + h)
    (Filter.Eventually.of_forall hJ0) hJU
  have hTwo : (0 : ℝ) ≤ 2 := by norm_num
  have hb := add_le_add (mul_le_mul_of_nonneg_left b2 hTwo) (mul_le_mul_of_nonneg_left b3 hTwo)
  have hcombine (z : ℝ) : 2 * z + 2 * z = 4 * z := by ring
  rw [hcombine] at hb
  exact b1.trans hb

/-- Step (d): integrate the pointwise substitution bound. -/
private theorem sv_stepD (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀)
    {Y h : ℝ} (hY : 0 < Y) (hh : 0 < h) :
    (∫ x in Y..(2 * Y + h), Jadd W h x) ≤
      (2 * Y + h) * (∫ x in Y..(2 * Y + h), Kmul W (2 * h / Y) x) := by
  have hv0 : (0 : ℝ) ≤ 2 * h / Y := by positivity
  have hYU : Y ≤ 2 * Y + h := by linarith
  have hJ := Jadd_intervalIntegrable hW hM hh.le Y (2 * Y + h)
  have hK := Kmul_intervalIntegrable hW hM hv0 Y (2 * Y + h)
  have hpt (x : ℝ) (hx : x ∈ Set.Icc Y (2 * Y + h)) :
      Jadd W h x ≤ (2 * Y + h) * Kmul W (2 * h / Y) x := by
    have hc := sv_stepC (Y := Y) (h := h) (x := x) hW hM hY hh hx.1
    have hm := mul_le_mul_of_nonneg_right hx.2 (Kmul_nonneg W hv0 x)
    exact hc.trans hm
  have hmono := intervalIntegral.integral_mono_on hYU hJ (hK.const_mul (2 * Y + h)) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono

/-- **Saffari–Vaughan**, with a common right endpoint. -/
theorem saffari_vaughan (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {Y h Bnd : ℝ} (hY : 0 < Y)
    (hh : 0 < h)
    (hB : ∀ v ∈ Set.Ioc 0 (2 * h / Y),
      (∫ x in Y..(2 * Y + h), ‖W (x * (1 + v)) - W x‖ ^ 2) ≤ Bnd) :
    (∫ x in Y..(2 * Y), ‖W (x + h) - W x‖ ^ 2) ≤ 8 * (2 * Y + h) / Y * Bnd := by
  have hv0 : (0 : ℝ) ≤ 2 * h / Y := by positivity
  have hYU : Y ≤ 2 * Y + h := by linarith
  have hU0 : 0 ≤ 2 * Y + h := by linarith
  have hB' (v : ℝ) (hv : v ∈ Set.Ioc 0 (2 * h / Y)) :
      (∫ x in Y..(2 * Y + h), Gmul W x v) ≤ Bnd := hB v hv
  have stepB := sv_stepB (Y := Y) (h := h) hW hM hY hh
  have stepD := sv_stepD (Y := Y) (h := h) hW hM hY hh
  have stepE := sv_stepE (Y := Y) (U := 2 * Y + h) (w := 2 * h / Y) (Bnd := Bnd)
    hW hM hYU hv0 hB'
  have hJE := stepD.trans (mul_le_mul_of_nonneg_left stepE hU0)
  have hFour : (0 : ℝ) ≤ 4 := by norm_num
  have hfin := stepB.trans (mul_le_mul_of_nonneg_left hJE hFour)
  have hgoal : h * (8 * (2 * Y + h) / Y * Bnd) = 4 * ((2 * Y + h) * (Bnd * (2 * h / Y))) := by
    simp only [div_eq_mul_inv]
    ring
  rw [← hgoal] at hfin
  change (∫ x in Y..(2 * Y), Fadd W x h) ≤ _
  exact le_of_mul_le_mul_left hfin hh

/-- The substitution `x = e^y`. -/
theorem mult_window_le (W : ℝ → ℂ) {Y U v : ℝ} (hY : 0 < Y) (hYU : Y ≤ U) (hv : 0 < v)
    (hint : Integrable fun y => ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2) :
    (∫ x in Y..U, ‖W (x * (1 + v)) - W x‖ ^ 2) ≤
      U * ∫ y, ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2 := by
  have hU : 0 < U := hY.trans_le hYU
  have h1v : 0 < 1 + v := by linarith
  set g : ℝ → ℝ := fun x => ‖W (x * (1 + v)) - W x‖ ^ 2 with hg
  have himg : Real.exp '' Set.Icc (Real.log Y) (Real.log U) = Set.Icc Y U := by
    rw [Real.image_exp_Icc, Real.exp_log hY, Real.exp_log hU]
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.Icc (Real.log Y) (Real.log U))
    (f := Real.exp) (f' := Real.exp) measurableSet_Icc
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [himg] at hsub
  rw [intervalIntegral.integral_of_le hYU, ← integral_Icc_eq_integral_Ioc, hsub]
  have hwin : ∀ y, g (Real.exp y) =
      ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2 := by
    intro y
    simp only [hg, win]
    rw [Real.exp_add, Real.exp_log h1v]
  calc ∫ y in Set.Icc (Real.log Y) (Real.log U), |Real.exp y| • g (Real.exp y)
      ≤ ∫ y in Set.Icc (Real.log Y) (Real.log U),
          U * ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_)
          (hint.const_mul U).integrableOn ?_
        · simp only [smul_eq_mul, hg]
          positivity
        · refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
          simp only [smul_eq_mul]
          rw [hwin y, abs_of_pos (Real.exp_pos y)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc Real.exp y ≤ Real.exp (Real.log U) := Real.exp_le_exp.mpr hy.2
            _ = U := Real.exp_log hU
    _ ≤ ∫ y, U * ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2 :=
        setIntegral_le_integral (hint.const_mul U)
          (Filter.Eventually.of_forall fun y => by positivity)
    _ = U * ∫ y, ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2 :=
        integral_const_mul _ _

/-- Integer windows from real ones. -/
theorem sum_windows_le (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) (Y h : ℕ) {Lip : ℝ}
    (hcomp : ∀ s : ℕ, ∀ x : ℝ, (s : ℝ) ≤ x → x < (s : ℝ) + 1 →
      ‖(W ((s : ℝ) + h) - W s) - (W (x + h) - W x)‖ ≤ Lip) :
    ∑ s ∈ Finset.Ico Y (2 * Y), ‖W ((s : ℝ) + h) - W s‖ ^ 2 ≤
      2 * (∫ x in (Y : ℝ)..((2 * Y : ℕ) : ℝ), ‖W (x + h) - W x‖ ^ 2) + 2 * Y * Lip ^ 2 := by
  set F : ℝ → ℝ := fun x => ‖W (x + h) - W x‖ ^ 2 with hF
  have hFmeas : Measurable F :=
    (((hW.comp (measurable_id.add_const _)).sub hW).norm).pow_const 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have hFint : ∀ a b, IntervalIntegrable F volume a b := fun a b =>
    intervalIntegrable_of_bdd hFmeas (fun x => by
      rw [abs_of_nonneg (hF0 x)]; exact sq_bound hM _ _) a b
  have hone : ∀ s : ℕ, ‖W ((s : ℝ) + h) - W s‖ ^ 2 ≤
      2 * (∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), F x) + 2 * Lip ^ 2 := by
    intro s
    have hs1 : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpt : ∀ x ∈ Set.Ioo (s : ℝ) ((s + 1 : ℕ) : ℝ),
        ‖W ((s : ℝ) + h) - W s‖ ^ 2 ≤ 2 * F x + 2 * Lip ^ 2 := by
      intro x hx
      have hx2 : x < (s : ℝ) + 1 := by have := hx.2; push_cast at this; exact this
      have hc := hcomp s x hx.1.le hx2
      have hn := norm_nonneg ((W ((s : ℝ) + h) - W s) - (W (x + h) - W x))
      have e : W ((s : ℝ) + h) - W s = (W (x + h) - W x) +
          ((W ((s : ℝ) + h) - W s) - (W (x + h) - W x)) := by ring
      have h3 := norm_add_le (W (x + h) - W x) ((W ((s : ℝ) + h) - W s) - (W (x + h) - W x))
      rw [← e] at h3
      have h4 := norm_nonneg (W ((s : ℝ) + h) - W s)
      have h5 := norm_nonneg (W (x + h) - W x)
      simp only [hF]
      nlinarith [sq_nonneg (‖W (x + h) - W x‖ - Lip)]
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hs1
      (intervalIntegrable_const (c := ‖W ((s : ℝ) + h) - W s‖ ^ 2))
      (((hFint _ _).const_mul 2).add (intervalIntegrable_const (c := 2 * Lip ^ 2))) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add ((hFint _ _).const_mul 2)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hm
    have e1 : ((s + 1 : ℕ) : ℝ) - (s : ℝ) = 1 := by push_cast; ring
    rw [e1, one_mul, one_mul] at hm
    exact hm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := F) (μ := volume)
    (a := fun k : ℕ => (k : ℝ)) (m := Y) (n := 2 * Y) (by omega) (fun k _ => hFint _ _)
  calc ∑ s ∈ Finset.Ico Y (2 * Y), ‖W ((s : ℝ) + h) - W s‖ ^ 2
      ≤ ∑ s ∈ Finset.Ico Y (2 * Y),
          (2 * (∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), F x) + 2 * Lip ^ 2) :=
        Finset.sum_le_sum fun s _ => hone s
    _ = 2 * (∫ x in (Y : ℝ)..((2 * Y : ℕ) : ℝ), F x) + 2 * Y * Lip ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul]
        have : ((2 * Y - Y : ℕ) : ℝ) = Y := by
          rw [show 2 * Y - Y = Y by omega]
        rw [this]
        ring

/-- **Additive windows.** From the mean square of the multiplicative windows of every ratio
`e^θ`, `0 < θ ≤ log (1 + 2h/Y)`, to the integer windows of length `h` starting in `[Y, 2Y)`. -/
theorem window_pipeline (hW : Measurable W) (hM : ∀ x, ‖W x‖ ≤ M₀) {Y h : ℕ} (hY : 1 ≤ Y)
    (hh : 1 ≤ h) {Lip Q₁ Q₂ Q₃ : ℝ} (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hcomp : ∀ s : ℕ, ∀ x : ℝ, (s : ℝ) ≤ x → x < (s : ℝ) + 1 →
      ‖(W ((s : ℝ) + h) - W s) - (W (x + h) - W x)‖ ≤ Lip)
    (hwin : ∀ θ : ℝ, 0 < θ → θ ≤ Real.log (1 + 2 * (h : ℝ) / Y) →
      Integrable (fun y => ‖win (fun y => W (Real.exp y)) θ y‖ ^ 2) ∧
      ∫ y, ‖win (fun y => W (Real.exp y)) θ y‖ ^ 2 ≤ Q₁ * θ + Q₂ * θ ^ 2 + Q₃) :
    ∑ s ∈ Finset.Ico Y (2 * Y), ‖W ((s : ℝ) + h) - W s‖ ^ 2 ≤
      16 * (2 * (Y : ℝ) + h) ^ 2 / Y *
        (Q₁ * (2 * (h : ℝ) / Y) + Q₂ * (2 * (h : ℝ) / Y) ^ 2 + Q₃) + 2 * Y * Lip ^ 2 := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set v₀ : ℝ := 2 * (h : ℝ) / Y with hv₀
  have hv₀pos : 0 < v₀ := by positivity
  have h1 := sum_windows_le hW hM Y h hcomp
  have hYU : (Y : ℝ) ≤ 2 * (Y : ℝ) + h := by linarith
  have h2 := saffari_vaughan hW hM (Y := (Y : ℝ)) (h := (h : ℝ))
    (Bnd := (2 * (Y : ℝ) + h) * (Q₁ * v₀ + Q₂ * v₀ ^ 2 + Q₃)) hY0 hh0 (fun v hv => by
      have hv0 : 0 < v := hv.1
      have hθ0 : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
      have hθv : Real.log (1 + v) ≤ v := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + v by linarith)
        linarith
      have hθle : Real.log (1 + v) ≤ Real.log (1 + v₀) :=
        Real.log_le_log (by linarith) (by linarith [hv.2])
      obtain ⟨hi, hb⟩ := hwin _ hθ0 hθle
      have hm := mult_window_le W hY0 hYU hv0 hi
      have hvv : v ≤ v₀ := hv.2
      have hsq : Real.log (1 + v) ^ 2 ≤ v₀ ^ 2 := pow_le_pow_left₀ hθ0.le (hθv.trans hvv) 2
      have hb2 : Q₁ * Real.log (1 + v) + Q₂ * Real.log (1 + v) ^ 2 + Q₃ ≤
          Q₁ * v₀ + Q₂ * v₀ ^ 2 + Q₃ := by
        have := mul_le_mul_of_nonneg_left (hθv.trans hvv) hQ₁
        have := mul_le_mul_of_nonneg_left hsq hQ₂
        linarith
      calc _ ≤ (2 * (Y : ℝ) + h) * ∫ y, ‖win (fun y => W (Real.exp y)) (Real.log (1 + v)) y‖ ^ 2 := hm
        _ ≤ (2 * (Y : ℝ) + h) * (Q₁ * v₀ + Q₂ * v₀ ^ 2 + Q₃) :=
            mul_le_mul_of_nonneg_left (hb.trans hb2) (by linarith))
  have hcast : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; ring
  rw [hcast] at h1
  have e : 16 * (2 * (Y : ℝ) + h) ^ 2 / Y * (Q₁ * v₀ + Q₂ * v₀ ^ 2 + Q₃) =
      2 * (8 * (2 * (Y : ℝ) + h) / Y * ((2 * (Y : ℝ) + h) * (Q₁ * v₀ + Q₂ * v₀ ^ 2 + Q₃))) := by
    field_simp
    ring
  rw [e]
  linarith

end sv

end

end Goldbach.DSBox
