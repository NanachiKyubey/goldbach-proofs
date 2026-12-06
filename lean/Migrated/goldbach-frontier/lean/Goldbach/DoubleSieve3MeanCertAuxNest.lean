import Goldbach.DoubleSieve3MeanCertAuxGrid

/-! Double sieve 3, module C2: nested integrals over unit cells (the common tool of Lemmas M1, M2).

`unest Λ [q₁, …, q_k] r = ∫₀¹ q₁(v₁) ∫₀¹ q₂(v₂) ⋯ ∫₀¹ q_k(v_k) Λ(r - v₁ - ⋯ - v_k)`: a leaf `Λ` of the
remaining budget and one weight per level.  A box `∏ [m_i/S, (m_i+1)/S]` with the weights `1/u_i` is
`unest` with the weights `1/(m_i + v)` (`u = (m + v)/S`, `du/u = dv/(m+v)`); `ds3IntBox` is the case
`S = 524` (`intBox_eq_unest`).

* Leaves are measurable and bounded on compact intervals (`LOK`), weights are measurable and bounded on
  `[0, 1]` (`WOK`); then every partial integral is again a leaf (`unest_LOK`), so all inner integrands are
  interval integrable (`iint_mul`).
* Linearity in the leaf, congruence on the leaf range `[r - k, r]`, shifts, the absolute comparison
  `|unest Λ qs r| ≤ unest Λ' qs' r` (`unest_abs_le`), and the swap of the first two levels (Fubini,
  `unest_swap`). -/

namespace Goldbach.DoubleSieve3MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-! ### Leaves and weights -/

/-- A leaf: measurable and bounded on every compact interval. -/
structure LOK (Λ : ℝ → ℝ) : Prop where
  meas : Measurable Λ
  bdd : ∀ a b : ℝ, ∃ M, ∀ y ∈ Icc a b, |Λ y| ≤ M

/-- A weight: measurable and bounded on `[0, 1]`. -/
structure WOK (q : ℝ → ℝ) : Prop where
  meas : Measurable q
  bdd : ∃ C, ∀ v ∈ Icc (0:ℝ) 1, |q v| ≤ C

lemma LOK.of_continuous {Λ : ℝ → ℝ} (h : Continuous Λ) : LOK Λ := by
  refine ⟨h.measurable, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩

lemma LOK.const (c : ℝ) : LOK fun _ => c := LOK.of_continuous continuous_const

lemma LOK.add {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : LOK Λ₁) (h₂ : LOK Λ₂) : LOK fun y => Λ₁ y + Λ₂ y := by
  refine ⟨h₁.meas.add h₂.meas, fun a b => ?_⟩
  obtain ⟨M₁, hM₁⟩ := h₁.bdd a b
  obtain ⟨M₂, hM₂⟩ := h₂.bdd a b
  exact ⟨M₁ + M₂, fun y hy => (abs_add_le _ _).trans (add_le_add (hM₁ y hy) (hM₂ y hy))⟩

lemma LOK.mul {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : LOK Λ₁) (h₂ : LOK Λ₂) : LOK fun y => Λ₁ y * Λ₂ y := by
  refine ⟨h₁.meas.mul h₂.meas, fun a b => ?_⟩
  obtain ⟨M₁, hM₁⟩ := h₁.bdd a b
  obtain ⟨M₂, hM₂⟩ := h₂.bdd a b
  refine ⟨M₁ * M₂, fun y hy => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM₁ y hy) (hM₂ y hy) (abs_nonneg _) ((abs_nonneg _).trans (hM₁ y hy))

lemma LOK.neg {Λ : ℝ → ℝ} (h : LOK Λ) : LOK fun y => -Λ y := by
  refine ⟨h.meas.neg, fun a b => ?_⟩
  obtain ⟨M, hM⟩ := h.bdd a b
  exact ⟨M, fun y hy => by rw [abs_neg]; exact hM y hy⟩

lemma LOK.sub {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : LOK Λ₁) (h₂ : LOK Λ₂) : LOK fun y => Λ₁ y - Λ₂ y := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

lemma LOK.abs {Λ : ℝ → ℝ} (h : LOK Λ) : LOK fun y => |Λ y| := by
  refine ⟨h.meas.abs, fun a b => ?_⟩
  obtain ⟨M, hM⟩ := h.bdd a b
  exact ⟨M, fun y hy => by rw [abs_abs]; exact hM y hy⟩

lemma LOK.comp_sub {Λ : ℝ → ℝ} (h : LOK Λ) (c : ℝ) : LOK fun y => Λ (y - c) := by
  refine ⟨h.meas.comp (measurable_id.sub_const c), fun a b => ?_⟩
  obtain ⟨M, hM⟩ := h.bdd (a - c) (b - c)
  exact ⟨M, fun y hy => hM _ ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩

lemma LOK.comp_div {Λ : ℝ → ℝ} (h : LOK Λ) {c : ℝ} (hc : 0 < c) : LOK fun y => Λ (y / c) := by
  refine ⟨h.meas.comp (measurable_id.div_const c), fun a b => ?_⟩
  obtain ⟨M, hM⟩ := h.bdd (a / c) (b / c)
  exact ⟨M, fun y hy => hM _ ⟨div_le_div_of_nonneg_right hy.1 hc.le,
    div_le_div_of_nonneg_right hy.2 hc.le⟩⟩

/-- The indicator `1[c ≤ y]` times a leaf. -/
lemma LOK.ind {Λ : ℝ → ℝ} (h : LOK Λ) (c : ℝ) : LOK fun y => if c ≤ y then Λ y else 0 := by
  refine ⟨Measurable.ite measurableSet_Ici h.meas measurable_const, fun a b => ?_⟩
  obtain ⟨M, hM⟩ := h.bdd a b
  refine ⟨M, fun y hy => ?_⟩
  split_ifs
  · exact hM y hy
  · simpa using (abs_nonneg _).trans (hM y hy)

lemma WOK.of_continuousOn {q : ℝ → ℝ} (hm : Measurable q) (h : ContinuousOn q (Icc 0 1)) : WOK q := by
  refine ⟨hm, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨C, fun v hv => by simpa [Real.norm_eq_abs] using hC v hv⟩

lemma WOK.of_continuous {q : ℝ → ℝ} (h : Continuous q) : WOK q :=
  WOK.of_continuousOn h.measurable h.continuousOn

lemma WOK.const (c : ℝ) : WOK fun _ => c := WOK.of_continuous continuous_const

/-- An interval-integrable product of a weight and a shifted leaf. -/
lemma iint_mul {q N : ℝ → ℝ} (hq : WOK q) (hN : LOK N) (r : ℝ) :
    IntervalIntegrable (fun v => q v * N (r - v)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  obtain ⟨C, hC⟩ := hq.bdd
  obtain ⟨M, hM⟩ := hN.bdd (r - 1) r
  have hmeas : Measurable fun v => q v * N (r - v) :=
    hq.meas.mul (hN.meas.comp (measurable_const.sub measurable_id))
  refine Measure.integrableOn_of_bounded (M := C * M) (by simp) hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun v hv => ?_)
  have hv' : v ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hv
  have h1 := hC v hv'
  have h2 := hM (r - v) ⟨by linarith only [hv'.2], by linarith only [hv'.1]⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma iint_shift {N : ℝ → ℝ} (hN : LOK N) (r : ℝ) :
    IntervalIntegrable (fun v => N (r - v)) volume 0 1 := by
  simpa using iint_mul (WOK.const 1) hN r

/-! ### The nested integral -/

/-- Nested integral over unit cells with a leaf of the remaining budget and one weight per level. -/
def unest (Λ : ℝ → ℝ) : List (ℝ → ℝ) → ℝ → ℝ
  | [], r => Λ r
  | q :: qs, r => ∫ v in (0:ℝ)..1, q v * unest Λ qs (r - v)

@[simp] lemma unest_nil (Λ : ℝ → ℝ) (r : ℝ) : unest Λ [] r = Λ r := rfl

lemma unest_cons (Λ : ℝ → ℝ) (q : ℝ → ℝ) (qs : List (ℝ → ℝ)) (r : ℝ) :
    unest Λ (q :: qs) r = ∫ v in (0:ℝ)..1, q v * unest Λ qs (r - v) := rfl

/-- Every partial nested integral of a leaf is a leaf. -/
lemma unest_LOK {Λ : ℝ → ℝ} (hΛ : LOK Λ) :
    ∀ {qs : List (ℝ → ℝ)}, (∀ q ∈ qs, WOK q) → LOK (unest Λ qs)
  | [], _ => hΛ
  | q :: qs, hqs => by
    have hq := hqs q (by simp)
    have ih := unest_LOK hΛ (qs := qs) (fun q' hq' => hqs q' (by simp [hq']))
    refine ⟨?_, fun a b => ?_⟩
    · have hF : Measurable (fun p : ℝ × ℝ => q p.2 * unest Λ qs (p.1 - p.2)) :=
        (hq.meas.comp measurable_snd).mul (ih.meas.comp (measurable_fst.sub measurable_snd))
      have hm := (hF.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable
      have heq : unest Λ (q :: qs) = fun r => ∫ v in Ioc (0:ℝ) 1, q v * unest Λ qs (r - v) := by
        funext r
        rw [unest_cons, intervalIntegral.integral_of_le zero_le_one]
      rw [heq]
      exact hm
    · obtain ⟨C, hC⟩ := hq.bdd
      obtain ⟨M, hM⟩ := ih.bdd (a - 1) b
      refine ⟨C * M * 1, fun r hr => ?_⟩
      rw [unest_cons]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C * M)
        (f := fun v => q v * unest Λ qs (r - v)) (fun v hv => by
          rw [uIoc_of_le zero_le_one] at hv
          have hv' : v ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hv
          have h1 := hC v hv'
          have h2 := hM (r - v) ⟨by linarith only [hr.1, hv'.2], by linarith only [hr.2, hv'.1]⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
      simpa [Real.norm_eq_abs] using hb

lemma iint_unest {Λ q : ℝ → ℝ} {qs : List (ℝ → ℝ)} (hΛ : LOK Λ) (hqs : ∀ q ∈ qs, WOK q)
    (hq : WOK q) (r : ℝ) : IntervalIntegrable (fun v => q v * unest Λ qs (r - v)) volume 0 1 :=
  iint_mul hq (unest_LOK hΛ hqs) r

private lemma weights_tail {q : ℝ → ℝ} {qs : List (ℝ → ℝ)} (h : ∀ q' ∈ q :: qs, WOK q') :
    WOK q ∧ ∀ q' ∈ qs, WOK q' :=
  ⟨h q (by simp), fun q' hq' => h q' (by simp [hq'])⟩

private lemma range_tail {r v : ℝ} {n : ℕ} (hv : v ∈ Icc (0:ℝ) 1) {y : ℝ}
    (hy : y ∈ Icc (r - v - n) (r - v)) : y ∈ Icc (r - ((n + 1 : ℕ) : ℝ)) r := by
  push_cast
  exact ⟨by linarith only [hy.1, hv.2], by linarith only [hy.2, hv.1]⟩

/-! ### Linearity, congruence and shifts in the leaf -/

lemma unest_add {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : LOK Λ₁) (h₂ : LOK Λ₂) (qs : List (ℝ → ℝ))
    (hqs : ∀ q ∈ qs, WOK q) (r : ℝ) :
    unest (fun y => Λ₁ y + Λ₂ y) qs r = unest Λ₁ qs r + unest Λ₂ qs r := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq, hqs'⟩ := weights_tail hqs
    simp only [unest_cons]
    rw [← intervalIntegral.integral_add (iint_unest h₁ hqs' hq r) (iint_unest h₂ hqs' hq r)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [ih hqs', mul_add]

lemma unest_sub {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : LOK Λ₁) (h₂ : LOK Λ₂) (qs : List (ℝ → ℝ))
    (hqs : ∀ q ∈ qs, WOK q) (r : ℝ) :
    unest (fun y => Λ₁ y - Λ₂ y) qs r = unest Λ₁ qs r - unest Λ₂ qs r := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq, hqs'⟩ := weights_tail hqs
    simp only [unest_cons]
    rw [← intervalIntegral.integral_sub (iint_unest h₁ hqs' hq r) (iint_unest h₂ hqs' hq r)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [ih hqs', mul_sub]

lemma unest_const_mul (c : ℝ) (Λ : ℝ → ℝ) (qs : List (ℝ → ℝ)) (r : ℝ) :
    unest (fun y => c * Λ y) qs r = c * unest Λ qs r := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih =>
    simp only [unest_cons, ih]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring

lemma unest_shift (Λ : ℝ → ℝ) (c : ℝ) (qs : List (ℝ → ℝ)) (r : ℝ) :
    unest (fun y => Λ (y - c)) qs r = unest Λ qs (r - c) := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih =>
    simp only [unest_cons, ih]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [sub_right_comm r c v]

/-- Congruence of leaves on the leaf range `[r - k, r]`. -/
lemma unest_congr {Λ₁ Λ₂ : ℝ → ℝ} (qs : List (ℝ → ℝ)) (r : ℝ)
    (h : ∀ y ∈ Icc (r - qs.length) r, Λ₁ y = Λ₂ y) : unest Λ₁ qs r = unest Λ₂ qs r := by
  induction qs generalizing r with
  | nil => exact h r ⟨by simp, le_rfl⟩
  | cons q qs ih =>
    simp only [unest_cons]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le zero_le_one] at hv
    rw [ih (r - v) fun y hy => h y (range_tail hv hy)]

/-- Congruence of the weights on `[0, 1]`. -/
lemma unest_congr_weights (Λ : ℝ → ℝ) {qs qs' : List (ℝ → ℝ)}
    (h : List.Forall₂ (fun q q' => ∀ v ∈ Icc (0:ℝ) 1, q v = q' v) qs qs') (r : ℝ) :
    unest Λ qs r = unest Λ qs' r := by
  induction h generalizing r with
  | nil => rfl
  | cons hqq _ ih =>
    simp only [unest_cons]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le zero_le_one] at hv
    simp only [hqq v hv, ih]

/-! ### Comparison -/

lemma unest_nonneg {Λ : ℝ → ℝ} (qs : List (ℝ → ℝ)) (hqs : ∀ q ∈ qs, ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ q v)
    (r : ℝ) (h : ∀ y ∈ Icc (r - qs.length) r, 0 ≤ Λ y) : 0 ≤ unest Λ qs r := by
  induction qs generalizing r with
  | nil => exact h r ⟨by simp, le_rfl⟩
  | cons q qs ih =>
    rw [unest_cons]
    refine intervalIntegral.integral_nonneg zero_le_one fun v hv => ?_
    exact mul_nonneg (hqs q (by simp) v hv) (ih (fun q' hq' => hqs q' (by simp [hq'])) (r - v)
      fun y hy => h y (range_tail hv hy))

/-- The absolute comparison: `|Λ| ≤ Λ'` on the leaf range and `|q_i| ≤ q'_i` on `[0, 1]`. -/
lemma unest_abs_le {Λ Λ' : ℝ → ℝ} (hΛ : LOK Λ) (hΛ' : LOK Λ') {qs qs' : List (ℝ → ℝ)}
    (hqs : ∀ q ∈ qs, WOK q) (hqs' : ∀ q ∈ qs', WOK q)
    (hle : List.Forall₂ (fun q q' => ∀ v ∈ Icc (0:ℝ) 1, |q v| ≤ q' v) qs qs') (r : ℝ)
    (h : ∀ y ∈ Icc (r - qs.length) r, |Λ y| ≤ Λ' y) : |unest Λ qs r| ≤ unest Λ' qs' r := by
  induction hle generalizing r with
  | nil => exact h r ⟨by simp, le_rfl⟩
  | @cons q q' qs qs' hqq _ ih =>
    obtain ⟨hq, hqs₁⟩ := weights_tail hqs
    obtain ⟨hq', hqs₁'⟩ := weights_tail hqs'
    simp only [unest_cons]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one (iint_unest hΛ hqs₁ hq r).abs
      (iint_unest hΛ' hqs₁' hq' r) fun v hv => ?_
    have h1 := hqq v hv
    have h2 := ih hqs₁ hqs₁' (r - v) fun y hy => h y (range_tail hv hy)
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- Monotonicity in the leaf for nonnegative weights. -/
lemma unest_mono {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : LOK Λ₁) (h₂ : LOK Λ₂) (qs : List (ℝ → ℝ))
    (hqs : ∀ q ∈ qs, WOK q) (hpos : ∀ q ∈ qs, ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ q v) (r : ℝ)
    (h : ∀ y ∈ Icc (r - qs.length) r, Λ₁ y ≤ Λ₂ y) : unest Λ₁ qs r ≤ unest Λ₂ qs r := by
  have hn := unest_nonneg (Λ := fun y => Λ₂ y - Λ₁ y) qs hpos r fun y hy => sub_nonneg.2 (h y hy)
  rw [unest_sub h₂ h₁ qs hqs] at hn
  linarith only [hn]

/-! ### Swapping the first two levels (Fubini) -/

lemma unest_swap {Λ : ℝ → ℝ} (hΛ : LOK Λ) {p q : ℝ → ℝ} (hp : WOK p) (hq : WOK q)
    {qs : List (ℝ → ℝ)} (hqs : ∀ q ∈ qs, WOK q) (r : ℝ) :
    unest Λ (p :: q :: qs) r = unest Λ (q :: p :: qs) r := by
  have hN := unest_LOK hΛ hqs
  set N := unest Λ qs
  let F : ℝ → ℝ → ℝ := fun v w => p v * (q w * N (r - v - w))
  have hF : IntegrableOn (Function.uncurry F) (uIoc (0:ℝ) 1 ×ˢ uIoc (0:ℝ) 1) := by
    obtain ⟨C, hC⟩ := hp.bdd
    obtain ⟨D, hD⟩ := hq.bdd
    obtain ⟨M, hM⟩ := hN.bdd (r - 2) r
    have hmeas : Measurable (Function.uncurry F) := by
      change Measurable fun z : ℝ × ℝ => p z.1 * (q z.2 * N (r - z.1 - z.2))
      exact (hp.meas.comp measurable_fst).mul ((hq.meas.comp measurable_snd).mul
        (hN.meas.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))
    have hfin : volume (uIoc (0:ℝ) 1 ×ˢ uIoc (0:ℝ) 1) ≠ ⊤ := by
      rw [uIoc_of_le zero_le_one]
      exact ((measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
        ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne
    refine Measure.integrableOn_of_bounded (M := C * (D * M)) hfin hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_uIoc)).2
      (Eventually.of_forall fun z hz => ?_)
    rw [uIoc_of_le zero_le_one] at hz
    have hv : z.1 ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hz.1
    have hw : z.2 ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hz.2
    have h1 := hC _ hv
    have h2 := hD _ hw
    have h3 := hM (r - z.1 - z.2) ⟨by linarith only [hv.2, hw.2], by linarith only [hv.1, hw.1]⟩
    change ‖p z.1 * (q z.2 * N (r - z.1 - z.2))‖ ≤ C * (D * M)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hD0 : 0 ≤ D := (abs_nonneg _).trans h2
    exact mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) hD0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans h1)
  have hswap := intervalIntegral_intervalIntegral_swap hF
  simp only [unest_cons]
  calc
    (∫ v in (0:ℝ)..1, p v * ∫ w in (0:ℝ)..1, q w * N (r - v - w))
        = ∫ v in (0:ℝ)..1, ∫ w in (0:ℝ)..1, F v w := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [← intervalIntegral.integral_const_mul]
    _ = ∫ w in (0:ℝ)..1, ∫ v in (0:ℝ)..1, F v w := hswap
    _ = ∫ w in (0:ℝ)..1, q w * ∫ v in (0:ℝ)..1, p v * N (r - w - v) := by
          refine intervalIntegral.integral_congr fun w _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun v _ => ?_
          simp only [F, sub_right_comm r v w]
          ring

end

end Goldbach.DoubleSieve3MeanCert
