import Goldbach.DoubleSieve3ProfileMassNest

/-! # Double sieve 3 · A2m: cells in logarithmic coordinates (grid 524)

`wq t = 524 log t / log x`; a real `t ≥ 1` has `ds3CellX X t = c` iff `x^{c/524} ≤ t < x^{(c+1)/524}`.
The substitution `t = x^{(c+s)/524}` (`dt/t = (log x/524) ds`, `cell_cov`) keeps the factor
`1/log t = 524/(log x · (c+s))` exact. `Tn` is the iterated integral over cells with weights in the
cell coordinates `s_i`; `tn_le`: `Tn ≤ (log x/524)^k · Sn` at the shifted argument. -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace Ds3Am

open DsA1

/-- Lower end of the integrals. -/
def zQ (X : ℕ) : ℝ := (sr2Z X ds3Theta : ℝ)

/-- Logarithmic coordinate in units of cells. -/
def wq (X : ℕ) (t : ℝ) : ℝ := 524 * Real.log t / Real.log (x X)

/-- Cell indicator. -/
def cq (X c : ℕ) (t : ℝ) : ℝ := if ds3CellX X t = c then 1 else 0

/-- The ends of a cell. -/
def qA (X c : ℕ) : ℝ := Real.exp (Real.log (x X) * c / 524)
def qB (X c : ℕ) : ℝ := Real.exp (Real.log (x X) * ((c : ℝ) + 1) / 524)

lemma zQ_facts {X : ℕ} (hX : 16 ≤ X) :
    2 ≤ zQ X ∧ zQ X ≤ x X ∧ 1 < x X ∧ 17 / 131 * Real.log (x X) ≤ Real.log (zQ X) := by
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 < x X := by linarith
  have hv1 : 1 < x X ^ ds3Theta := Real.one_lt_rpow hx1 (by norm_num [ds3Theta])
  have hvx : x X ^ ds3Theta ≤ x X := by
    calc x X ^ ds3Theta ≤ x X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [ds3Theta])
      _ = x X := Real.rpow_one _
  have hge : x X ^ ds3Theta ≤ zQ X := Nat.le_ceil _
  refine ⟨?_, ?_, hx1, ?_⟩
  · have : 1 < sr2Z X ds3Theta := Nat.lt_ceil.mpr (by exact_mod_cast hv1)
    unfold zQ
    exact_mod_cast this
  · unfold zQ sr2Z
    have : ⌈x X ^ ds3Theta⌉₊ ≤ X := Nat.ceil_le.mpr (by simpa [x] using hvx)
    unfold x
    exact_mod_cast this
  · have h := Real.log_le_log (by positivity) hge
    rw [Real.log_rpow (by linarith)] at h
    simpa [ds3Theta] using h

lemma cq_nonneg (X c : ℕ) (t : ℝ) : 0 ≤ cq X c t := by unfold cq; split_ifs <;> norm_num
lemma cq_le_one (X c : ℕ) (t : ℝ) : cq X c t ≤ 1 := by unfold cq; split_ifs <;> norm_num

lemma measurable_wq (X : ℕ) : Measurable (wq X) := by
  unfold wq; exact (measurable_const.mul Real.measurable_log).div_const _

lemma measurable_cellQ (X : ℕ) : Measurable (ds3CellX X) := by
  unfold ds3CellX
  exact Measurable.nat_floor ((measurable_const.mul Real.measurable_log).div_const _)

lemma measurable_cq (X c : ℕ) : Measurable (cq X c) := by
  unfold cq
  exact Measurable.ite ((measurable_cellQ X) (measurableSet_singleton c)) measurable_const
    measurable_const

lemma wq_div {X : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : wq X (a / b) = wq X a - wq X b := by
  unfold wq; rw [Real.log_div ha.ne' hb.ne']; ring

lemma wq_mul {X : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : wq X (a * b) = wq X a + wq X b := by
  unfold wq; rw [Real.log_mul ha.ne' hb.ne']; ring

lemma wq_exp (X : ℕ) (hx : 1 < x X) (v : ℝ) : wq X (Real.exp (Real.log (x X) * v / 524)) = v := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wq; rw [Real.log_exp]; field_simp

lemma wq_mono {X : ℕ} (hx : 1 < x X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : wq X a ≤ wq X b := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wq
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) (by norm_num)) hl.le

lemma exp_wq {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 0 < t) :
    Real.exp (Real.log (x X) * wq X t / 524) = t := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wq
  rw [show Real.log (x X) * (524 * Real.log t / Real.log (x X)) / 524 = Real.log t by field_simp,
    Real.exp_log ht]

lemma cellQ_eq_floor (X : ℕ) (t : ℝ) : ds3CellX X t = ⌊wq X t⌋₊ := rfl

lemma wq_nonneg {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ wq X t := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wq; exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ht)) hl.le

/-- Cell coordinates of reals `t ≥ 1`. -/
lemma cell_coord {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) {c : ℕ} (h : ds3CellX X t = c) :
    (c : ℝ) ≤ wq X t ∧ wq X t < c + 1 := by
  rw [cellQ_eq_floor, Nat.floor_eq_iff (wq_nonneg hx ht)] at h
  exact h

lemma cell_mem {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) {c : ℕ} (h : ds3CellX X t = c) :
    qA X c ≤ t ∧ t < qB X c := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have ht0 : 0 < t := by linarith
  obtain ⟨h1, h2⟩ := cell_coord hx ht h
  rw [← exp_wq hx ht0]
  unfold qA qB
  constructor
  · apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left h1 hl.le
    linarith
  · apply Real.exp_lt_exp.mpr
    have := mul_lt_mul_of_pos_left h2 hl
    linarith

lemma qA_pos (X c : ℕ) : 0 < qA X c := Real.exp_pos _

lemma cellQ_le {X : ℕ} (hx : 1 < x X) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ x X) :
    ds3CellX X u ≤ 524 := by
  unfold ds3CellX
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have h1 : 524 * Real.log u / Real.log (x X) ≤ 524 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.log_le_log hu0 hu]
  have := Nat.floor_le_floor h1
  simpa using this

lemma cellQ_ge {X : ℕ} (hx : 1 < x X) (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X))
    (hZ : 2 ≤ zQ X) {t : ℝ} (ht : zQ X ≤ t) : 68 ≤ ds3CellX X t := by
  have hl := Real.log_pos hx
  unfold ds3CellX
  apply Nat.le_floor
  have h := Real.log_le_log (by linarith) ht
  rw [le_div_iff₀ hl]
  push_cast
  linarith

/-- The substitution `t = x^{(c+s)/524}` on a cell. -/
lemma cell_cov {X : ℕ} (hx : 1 < x X) (c : ℕ) (φ : ℝ → ℝ) :
    ∫ t in Icc (qA X c) (qB X c), φ (wq X t) / t =
      Real.log (x X) / 524 * ∫ s in Icc (0 : ℝ) 1, φ (c + s) := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  set f : ℝ → ℝ := fun s => Real.exp (Real.log (x X) * ((c : ℝ) + s) / 524) with hf
  have hfd : ∀ s, HasDerivAt f (Real.log (x X) / 524 * f s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Real.log (x X) * ((c : ℝ) + s) / 524)
        (Real.log (x X) / 524) s := by
      have := ((hasDerivAt_id s).const_add (c : ℝ)).const_mul (Real.log (x X))
      have := this.div_const 524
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
  have himage : f '' Icc 0 1 = Icc (qA X c) (qB X c) := by
    have h0 : f 0 = qA X c := by simp [hf, qA]
    have h1 : f 1 = qB X c := by simp [hf, qB]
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
  have hw : wq X (f s) = (c : ℝ) + s := wq_exp X hx _
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), hw]
  field_simp

/-- One cell against a bounded nonnegative function of the logarithmic coordinate. -/
lemma cell_step {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X) (c : ℕ)
    {G : ℝ → ℝ} (hG : Measurable G) {C : ℝ} (h0 : ∀ w, 0 ≤ G w) (hC : ∀ w, G w ≤ C) :
    ∫ t in zQ X..x X, cq X c t / t * G (wq X t) ≤
      Real.log (x X) / 524 * ∫ s in (0 : ℝ)..1, G (c + s) := by
  set g : ℝ → ℝ := fun t => G (wq X t) / t with hg
  have hgm : Measurable g := (hG.comp (measurable_wq X)).div measurable_id
  have hg0 : ∀ t, 0 < t → 0 ≤ g t := fun t ht => div_nonneg (h0 _) ht.le
  have hA := qA_pos X c
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have hgi : IntegrableOn g (Icc (qA X c) (qB X c)) := by
    refine Measure.integrableOn_of_bounded (M := C / qA X c) (by simp) hgm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := hA.trans_le ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t ht0)]
    calc g t ≤ C / t := div_le_div_of_nonneg_right (hC _) ht0.le
      _ ≤ C / qA X c := div_le_div_of_nonneg_left hC0 hA ht.1
  have hset : MeasurableSet {t : ℝ | ds3CellX X t = c} :=
    (measurable_cellQ X) (measurableSet_singleton c)
  calc ∫ t in zQ X..x X, cq X c t / t * G (wq X t)
      = ∫ t in Ioc (zQ X) (x X) ∩ {t | ds3CellX X t = c}, g t := by
        rw [intervalIntegral.integral_of_le hZx, ← setIntegral_indicator hset]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        unfold cq
        by_cases h : ds3CellX X t = c
        · rw [if_pos h, indicator_of_mem (show t ∈ {t | ds3CellX X t = c} from h)]
          simp only [hg]; ring
        · rw [if_neg h, zero_div, zero_mul,
            indicator_of_notMem (show t ∉ {t | ds3CellX X t = c} from h)]
    _ ≤ ∫ t in Icc (qA X c) (qB X c), g t := by
        refine setIntegral_mono_set hgi ?_ ?_
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall fun t ht => hg0 t (hA.trans_le ht.1)
        · refine Filter.Eventually.of_forall fun t ht => ?_
          obtain ⟨⟨h1, -⟩, h2⟩ := ht
          have := cell_mem hx (by linarith) h2
          exact ⟨this.1, this.2.le⟩
    _ = Real.log (x X) / 524 * ∫ s in Icc (0 : ℝ) 1, G (c + s) := cell_cov hx c G
    _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

end Ds3Am

end

end Goldbach
