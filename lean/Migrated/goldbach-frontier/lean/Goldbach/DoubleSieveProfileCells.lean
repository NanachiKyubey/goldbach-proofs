import Goldbach.DoubleSieveProfileIH

/-! # Double sieve · A1: cells in logarithmic coordinates

`w t = 300 log t / log x`; a real `t ≥ 1` has `dsCellX X t = c` iff `x^{c/300} ≤ t < x^{(c+1)/300}`.
The substitution `t = x^{(c+s)/300}` (`dt/t = (log x/300) ds`) turns a cell integral of `φ(w t)/t`
into `(log x/300) ∫_0^1 φ(c+s) ds` (`cell_cov`), hence the level step
`∫_Z^x 1[cell t = c] (Fk k (W₂ - w t) - Fk k (W₁ - w t))/t ≤ (log x/300)(Fk (k+1) (W₂-c) - Fk (k+1) (W₁-c))`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- Logarithmic coordinate in units of cells. -/
def wl (X : ℕ) (t : ℝ) : ℝ := 300 * Real.log t / Real.log (x X)

/-- Cell indicator. -/
def ci (X c : ℕ) (t : ℝ) : ℝ := if dsCellX X t = c then 1 else 0

lemma ci_nonneg (X c : ℕ) (t : ℝ) : 0 ≤ ci X c t := by unfold ci; split_ifs <;> norm_num
lemma ci_le_one (X c : ℕ) (t : ℝ) : ci X c t ≤ 1 := by unfold ci; split_ifs <;> norm_num

lemma measurable_ci (X c : ℕ) : Measurable (ci X c) := by
  unfold ci
  exact Measurable.ite ((measurable_cellX X) (measurableSet_singleton c)) measurable_const
    measurable_const

lemma measurable_wl (X : ℕ) : Measurable (wl X) := by
  unfold wl; exact (measurable_const.mul Real.measurable_log).div_const _

/-- The lower end of a cell. -/
def cA (X c : ℕ) : ℝ := Real.exp (Real.log (x X) * c / 300)
/-- The upper end of a cell. -/
def cB (X c : ℕ) : ℝ := Real.exp (Real.log (x X) * ((c : ℝ) + 1) / 300)

lemma wl_div {X : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : wl X (a / b) = wl X a - wl X b := by
  unfold wl; rw [Real.log_div ha.ne' hb.ne']; ring

lemma wl_exp (X : ℕ) (hx : 1 < x X) (v : ℝ) : wl X (Real.exp (Real.log (x X) * v / 300)) = v := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wl; rw [Real.log_exp]; field_simp

lemma wl_mono {X : ℕ} (hx : 1 < x X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : wl X a ≤ wl X b := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wl
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) (by norm_num)) hl.le

lemma wl_le_iff {X : ℕ} (hx : 1 < x X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wl X a ≤ wl X b ↔ a ≤ b := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wl
  rw [div_le_div_iff_of_pos_right hl, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 300),
    Real.log_le_log_iff ha hb]

lemma cellX_eq_floor (X : ℕ) (t : ℝ) : dsCellX X t = ⌊wl X t⌋₊ := rfl

/-- Cells of reals `t ≥ 1`. -/
lemma cell_mem {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) {c : ℕ} (h : dsCellX X t = c) :
    cA X c ≤ t ∧ t < cB X c := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have ht0 : 0 < t := by linarith
  have hw : 0 ≤ wl X t := by
    unfold wl; exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ht)) hl.le
  rw [cellX_eq_floor, Nat.floor_eq_iff hw] at h
  obtain ⟨h1, h2⟩ := h
  unfold wl at h1 h2
  constructor
  · unfold cA
    rw [← Real.exp_log ht0]
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hl] at h1
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · unfold cB
    rw [← Real.exp_log ht0]
    apply Real.exp_lt_exp.mpr
    rw [div_lt_iff₀ hl] at h2
    rw [lt_div_iff₀ (by norm_num)]
    linarith

lemma cA_pos (X c : ℕ) : 0 < cA X c := Real.exp_pos _

/-- The substitution `t = x^{(c+s)/300}` on a cell. -/
lemma cell_cov {X : ℕ} (hx : 1 < x X) (c : ℕ) (φ : ℝ → ℝ) :
    ∫ t in Icc (cA X c) (cB X c), φ (wl X t) / t =
      Real.log (x X) / 300 * ∫ s in Icc (0 : ℝ) 1, φ (c + s) := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  set f : ℝ → ℝ := fun s => Real.exp (Real.log (x X) * ((c : ℝ) + s) / 300) with hf
  have hfd : ∀ s, HasDerivAt f (Real.log (x X) / 300 * f s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Real.log (x X) * ((c : ℝ) + s) / 300)
        (Real.log (x X) / 300) s := by
      have := ((hasDerivAt_id s).const_add (c : ℝ)).const_mul (Real.log (x X))
      have := this.div_const 300
      simpa using this
    have := h1.exp
    simpa [hf, mul_comm] using this
  have hmono : StrictMono f := fun a b hab => by
    simp only [hf]
    apply Real.exp_lt_exp.mpr
    have : Real.log (x X) * ((c : ℝ) + a) < Real.log (x X) * ((c : ℝ) + b) := by
      apply mul_lt_mul_of_pos_left _ hl; linarith
    linarith
  have hcont : Continuous f := by simp only [hf]; fun_prop
  have himage : f '' Icc 0 1 = Icc (cA X c) (cB X c) := by
    have h0 : f 0 = cA X c := by simp [hf, cA]
    have h1 : f 1 = cB X c := by simp [hf, cB]
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      rw [← h0, ← h1]
      exact ⟨hmono.monotone hs.1, hmono.monotone hs.2⟩
    · rw [← h0, ← h1]
      exact intermediate_value_Icc (by norm_num) hcont.continuousOn
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun s _ => (hfd s).hasDerivWithinAt) hmono.injective.injOn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  have hfs : 0 < f s := Real.exp_pos _
  have hw : wl X (f s) = (c : ℝ) + s := wl_exp X hx _
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), hw]
  field_simp

/-- The level step. -/
lemma level_step {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) (k c : ℕ)
    {W₁ W₂ : ℝ} (hW : W₁ ≤ W₂) :
    ∫ t in zR X..x X, ci X c t * ((Fk k (W₂ - wl X t) - Fk k (W₁ - wl X t)) / t) ≤
      Real.log (x X) / 300 * (Fk (k + 1) (W₂ - c) - Fk (k + 1) (W₁ - c)) := by
  set g : ℝ → ℝ := fun t => (Fk k (W₂ - wl X t) - Fk k (W₁ - wl X t)) / t with hg
  have hgm : Measurable g :=
    (((measurable_Fk k).comp (measurable_const.sub (measurable_wl X))).sub
      ((measurable_Fk k).comp (measurable_const.sub (measurable_wl X)))).div measurable_id
  have hg0 : ∀ t, 0 < t → 0 ≤ g t := fun t ht =>
    div_nonneg (sub_nonneg.mpr (Fk_mono k (by linarith))) ht.le
  have hA := cA_pos X c
  have hgi : IntegrableOn g (Icc (cA X c) (cB X c)) := by
    refine Measure.integrableOn_of_bounded (M := 1 / cA X c) (by simp) hgm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := hA.trans_le ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t ht0)]
    have h1 : Fk k (W₂ - wl X t) - Fk k (W₁ - wl X t) ≤ 1 := by
      linarith [Fk_le_one k (W₂ - wl X t), Fk_nonneg k (W₁ - wl X t)]
    calc g t ≤ 1 / t := div_le_div_of_nonneg_right h1 ht0.le
      _ ≤ 1 / cA X c := one_div_le_one_div_of_le hA ht.1
  have hset : MeasurableSet {t : ℝ | dsCellX X t = c} :=
    (measurable_cellX X) (measurableSet_singleton c)
  calc ∫ t in zR X..x X, ci X c t * g t
      = ∫ t in Ioc (zR X) (x X) ∩ {t | dsCellX X t = c}, g t := by
        rw [intervalIntegral.integral_of_le hZx, ← setIntegral_indicator hset]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        unfold ci
        by_cases h : dsCellX X t = c
        · rw [if_pos h, one_mul, indicator_of_mem (show t ∈ {t | dsCellX X t = c} from h)]
        · rw [if_neg h, zero_mul, indicator_of_notMem (show t ∉ {t | dsCellX X t = c} from h)]
    _ ≤ ∫ t in Icc (cA X c) (cB X c), g t := by
        refine setIntegral_mono_set hgi ?_ ?_
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall fun t ht => hg0 t (hA.trans_le ht.1)
        · refine Filter.Eventually.of_forall fun t ht => ?_
          obtain ⟨⟨h1, -⟩, h2⟩ := ht
          have := cell_mem hx (by linarith) h2
          exact ⟨this.1, this.2.le⟩
    _ = Real.log (x X) / 300 * ∫ s in Icc (0 : ℝ) 1, (Fk k (W₂ - (c + s)) - Fk k (W₁ - (c + s))) :=
        cell_cov hx c (fun v => Fk k (W₂ - v) - Fk k (W₁ - v))
    _ = _ := by
        congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
          Fk_succ, Fk_succ, ← intervalIntegral.integral_sub (Fk_ii k _ 0 1 (by norm_num))
            (Fk_ii k _ 0 1 (by norm_num))]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show Fk k (W₂ - (c + s)) - Fk k (W₁ - (c + s)) =
          Fk k (W₂ - c - s) - Fk k (W₁ - c - s)
        rw [sub_sub, sub_sub]

end DsA1

end

end Goldbach
