import Goldbach.DoubleSieveProfileCells

/-! # Double sieve · A1: four cells against a range of the product

`N4 (∏ 1[cell tᵢ = cᵢ] · 1(α < T ≤ β) / T) ≤ (log x/300)^4 (Fk 4 (w β - Σc) - Fk 4 (w α - Σc))`
(`lam_le`), by four level steps. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- The level functions. -/
def lev (X : ℕ) (α β : ℝ) (k : ℕ) (S P pre : ℝ) : ℝ :=
  pre * ((Real.log (x X) / 300) ^ k * (Fk k (wl X (β / P) - S) - Fk k (wl X (α / P) - S)) / P)

lemma measurable_lev (X : ℕ) (α β : ℝ) (k : ℕ) (S : ℝ) {γ : Type*} [MeasurableSpace γ]
    {P pre : γ → ℝ} (hP : Measurable P) (hpre : Measurable pre) :
    Measurable fun p => lev X α β k S (P p) (pre p) := by
  unfold lev
  have h1 : Measurable fun p => Fk k (wl X (β / P p) - S) :=
    (measurable_Fk k).comp (((measurable_wl X).comp (measurable_const.div hP)).sub_const S)
  have h2 : Measurable fun p => Fk k (wl X (α / P p) - S) :=
    (measurable_Fk k).comp (((measurable_wl X).comp (measurable_const.div hP)).sub_const S)
  exact hpre.mul ((measurable_const.mul (h1.sub h2)).div hP)

lemma lev_abs_le (X : ℕ) (hx : 1 < x X) (α β : ℝ) (k : ℕ) (S : ℝ) {P pre : ℝ} (hP : 1 ≤ P)
    (h0 : 0 ≤ pre) (h1 : pre ≤ 1) : |lev X α β k S P pre| ≤ (Real.log (x X) / 300) ^ k := by
  have hl : 0 ≤ Real.log (x X) / 300 := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have hd : |Fk k (wl X (β / P) - S) - Fk k (wl X (α / P) - S)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Fk_nonneg k (wl X (β / P) - S), Fk_le_one k (wl X (β / P) - S),
      Fk_nonneg k (wl X (α / P) - S), Fk_le_one k (wl X (α / P) - S)]
  unfold lev
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg h0, abs_of_nonneg (pow_nonneg hl k),
    abs_of_pos (by linarith : (0 : ℝ) < P)]
  calc pre * ((Real.log (x X) / 300) ^ k * |Fk k (wl X (β / P) - S) - Fk k (wl X (α / P) - S)| / P)
      ≤ 1 * ((Real.log (x X) / 300) ^ k * 1 / 1) := by
        gcongr
    _ = _ := by ring

/-- The generic level. -/
lemma level_gen {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (k c : ℕ) (S : ℝ) {P pre : ℝ} (hP : 0 < P) (hpre : 0 ≤ pre) :
    ∫ t in zR X..x X, lev X α β k S (P * t) (pre * ci X c t) ≤
      lev X α β (k + 1) (S + c) P pre := by
  have hl : 0 ≤ Real.log (x X) / 300 := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have hβ : 0 < β := hα.trans_le hαβ
  set K := pre * (Real.log (x X) / 300) ^ k / P with hK
  have hK0 : 0 ≤ K := by positivity
  have hW : wl X (α / P) - S ≤ wl X (β / P) - S := by
    have := wl_mono hx (div_pos hα hP) (div_le_div_of_nonneg_right hαβ hP.le)
    linarith
  have hcongr : ∫ t in zR X..x X, lev X α β k S (P * t) (pre * ci X c t) =
      ∫ t in zR X..x X, K * (ci X c t * ((Fk k ((wl X (β / P) - S) - wl X t) -
        Fk k ((wl X (α / P) - S) - wl X t)) / t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hZx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have e1 : wl X (β / (P * t)) = wl X (β / P) - wl X t := by
      rw [← div_div, wl_div (by positivity) ht0]
    have e2 : wl X (α / (P * t)) = wl X (α / P) - wl X t := by
      rw [← div_div, wl_div (by positivity) ht0]
    unfold lev
    rw [e1, e2, hK]
    field_simp
    ring_nf
  rw [hcongr, intervalIntegral.integral_const_mul]
  calc K * ∫ t in zR X..x X, ci X c t * ((Fk k ((wl X (β / P) - S) - wl X t) -
        Fk k ((wl X (α / P) - S) - wl X t)) / t)
      ≤ K * (Real.log (x X) / 300 * (Fk (k + 1) (wl X (β / P) - S - c) -
          Fk (k + 1) (wl X (α / P) - S - c))) :=
        mul_le_mul_of_nonneg_left (level_step hx hZ hZx k c hW) hK0
    _ = _ := by
        unfold lev
        rw [hK, sub_sub, sub_sub]
        ring

/-- Indicator of `α < T ≤ β` through `Fk 0`. -/
lemma ind_eq_Fk0 {X : ℕ} (hx : 1 < x X) {α β T : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hT : 0 < T) :
    (if α < T ∧ T ≤ β then (1 : ℝ) else 0) =
      Fk 0 (wl X (β / T) - 0) - Fk 0 (wl X (α / T) - 0) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hw1 : 0 ≤ wl X (β / T) ↔ T ≤ β := by
    have : wl X 1 = 0 := by simp [wl]
    rw [← this, wl_le_iff hx one_pos (by positivity), one_le_div hT]
  have hw2 : 0 ≤ wl X (α / T) ↔ T ≤ α := by
    have : wl X 1 = 0 := by simp [wl]
    rw [← this, wl_le_iff hx one_pos (by positivity), one_le_div hT]
  simp only [sub_zero, Fk_zero]
  by_cases h1 : T ≤ α
  · rw [if_neg (fun h => absurd h.1 (not_lt.mpr h1)), if_pos (hw1.mpr (h1.trans hαβ)),
      if_pos (hw2.mpr h1)]; ring
  · by_cases h2 : T ≤ β
    · rw [if_pos ⟨not_le.mp h1, h2⟩, if_pos (hw1.mpr h2), if_neg (fun h => h1 (hw2.mp h))]; ring
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 (hw1.mp h)),
        if_neg (fun h => h1 (hw2.mp h))]; ring

/-- The four-cell integrand. -/
def lamF (X : ℕ) (c₁ c₂ c₃ c₄ : ℕ) (α β : ℝ) (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ci X c₁ t₁ * ci X c₂ t₂ * ci X c₃ t₃ * ci X c₄ t₄ *
    ((if α < t₁ * t₂ * t₃ * t₄ ∧ t₁ * t₂ * t₃ * t₄ ≤ β then (1 : ℝ) else 0) / (t₁ * t₂ * t₃ * t₄))

lemma good4_lamF {X : ℕ} (hZ : 2 ≤ zR X) (c₁ c₂ c₃ c₄ : ℕ) (α β : ℝ) :
    Good4 (zR X) (x X) (lamF X c₁ c₂ c₃ c₄ α β) := by
  refine ⟨?_, 1, fun a ha b hb c hc d hd => ?_⟩
  · have m1 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.1) := measurable_fst.fst.fst
    have m2 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.2) := measurable_fst.fst.snd
    have m3 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.2) := measurable_fst.snd
    have m4 : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.2) := measurable_snd
    have hT := ((m1.mul m2).mul m3).mul m4
    refine (((((measurable_ci X c₁).comp m1).mul ((measurable_ci X c₂).comp m2)).mul
      ((measurable_ci X c₃).comp m3)).mul ((measurable_ci X c₄).comp m4)).mul ?_
    refine Measurable.div ?_ hT
    exact Measurable.ite ((measurableSet_lt measurable_const hT).inter
      (measurableSet_le hT measurable_const)) measurable_const measurable_const
  · have h1 : 1 ≤ a * b * c * d := by
      have := ha.1; have := hb.1; have := hc.1; have := hd.1
      have : (1 : ℝ) ≤ a := by linarith
      have : (1 : ℝ) ≤ b := by linarith
      have : (1 : ℝ) ≤ c := by linarith
      have : (1 : ℝ) ≤ d := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    unfold lamF
    have i1 := ci_nonneg X c₁ a; have i1' := ci_le_one X c₁ a
    have i2 := ci_nonneg X c₂ b; have i2' := ci_le_one X c₂ b
    have i3 := ci_nonneg X c₃ c; have i3' := ci_le_one X c₃ c
    have i4 := ci_nonneg X c₄ d; have i4' := ci_le_one X c₄ d
    have hind : 0 ≤ (if α < a * b * c * d ∧ a * b * c * d ≤ β then (1 : ℝ) else 0) ∧
        (if α < a * b * c * d ∧ a * b * c * d ≤ β then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hq : 0 ≤ (if α < a * b * c * d ∧ a * b * c * d ≤ β then (1 : ℝ) else 0) /
        (a * b * c * d) := div_nonneg hind.1 (by linarith)
    have hq1 : (if α < a * b * c * d ∧ a * b * c * d ≤ β then (1 : ℝ) else 0) /
        (a * b * c * d) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [hind.2]
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul i1' i2' i2 zero_le_one) i3' i3
      (by norm_num)) i4' i4 (by norm_num)) hq1 hq (by norm_num)
    simpa using this

lemma one_le_of_box {X : ℕ} (hZ : 2 ≤ zR X) {t : ℝ} (ht : t ∈ Icc (zR X) (x X)) : 1 ≤ t := by
  linarith [ht.1]

lemma pre_bounds (X : ℕ) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

lemma ci_bounds (X c : ℕ) (t : ℝ) : 0 ≤ ci X c t ∧ ci X c t ≤ 1 := ⟨ci_nonneg X c t, ci_le_one X c t⟩

/-- Four cells against a range of the product. -/
lemma lam_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (c₁ c₂ c₃ c₄ : ℕ) :
    N4 (zR X) (x X) (lamF X c₁ c₂ c₃ c₄ α β) ≤
      lev X α β 4 (0 + c₄ + c₃ + c₂ + c₁ : ℝ) 1 1 := by
  set f := lamF X c₁ c₂ c₃ c₄ α β with hfdef
  have hf := good4_lamF hZ c₁ c₂ c₃ c₄ α β
  have hl : 0 ≤ Real.log (x X) / 300 := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  -- level 4
  have sA : ∀ q ∈ D3 (zR X) (x X), l3 (zR X) (x X) f q ≤
      lev X α β 1 (0 + c₄) (q.1.1 * q.1.2 * q.2) (ci X c₁ q.1.1 * ci X c₂ q.1.2 * ci X c₃ q.2) := by
    intro q hq
    have hP : 0 < q.1.1 * q.1.2 * q.2 := by
      have := one_le_of_box hZ hq.1.1; have := one_le_of_box hZ hq.1.2
      have := one_le_of_box hZ hq.2; positivity
    have hpre : 0 ≤ ci X c₁ q.1.1 * ci X c₂ q.1.2 * ci X c₃ q.2 := by
      have := ci_nonneg X c₁ q.1.1; have := ci_nonneg X c₂ q.1.2; have := ci_nonneg X c₃ q.2
      positivity
    change ∫ t in zR X..x X, f q.1.1 q.1.2 q.2 t ≤ _
    rw [intervalIntegral.integral_congr (g := fun t => lev X α β 0 0 (q.1.1 * q.1.2 * q.2 * t)
      (ci X c₁ q.1.1 * ci X c₂ q.1.2 * ci X c₃ q.2 * ci X c₄ t)) fun t ht => ?_]
    · exact level_gen hx hZ hZx hα hαβ 0 c₄ 0 hP hpre
    · rw [uIcc_of_le hZx] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hT : 0 < q.1.1 * q.1.2 * q.2 * t := by positivity
      simp only [hfdef, lamF, lev]
      rw [ind_eq_Fk0 hx hα hαβ hT]
      ring
  -- level 3
  have gA : Good (zR X) (x X) (D2 (zR X) (x X)) (fun p : (ℝ × ℝ) × ℝ =>
      lev X α β 1 (0 + c₄) (p.1.1 * p.1.2 * p.2) (ci X c₁ p.1.1 * ci X c₂ p.1.2 * ci X c₃ p.2)) := by
    refine ⟨measurable_lev X α β 1 _ ((measurable_fst.fst.mul measurable_fst.snd).mul measurable_snd)
      ((((measurable_ci X c₁).comp measurable_fst.fst).mul ((measurable_ci X c₂).comp
        measurable_fst.snd)).mul ((measurable_ci X c₃).comp measurable_snd)),
      (Real.log (x X) / 300) ^ 1, fun b hb t ht => ?_⟩
    have h1 := one_le_of_box hZ hb.1; have h2 := one_le_of_box hZ hb.2
    have h3 := one_le_of_box hZ ht
    refine lev_abs_le X hx α β 1 _ ?_ ?_ ?_
    · calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    · exact (pre_bounds X (pre_bounds X (ci_bounds X c₁ _) (ci_bounds X c₂ _)) (ci_bounds X c₃ _)).1
    · exact (pre_bounds X (pre_bounds X (ci_bounds X c₁ _) (ci_bounds X c₂ _)) (ci_bounds X c₃ _)).2
  have sB : ∀ q ∈ D2 (zR X) (x X), l2 (zR X) (x X) f q ≤
      lev X α β 2 (0 + c₄ + c₃) (q.1 * q.2) (ci X c₁ q.1 * ci X c₂ q.2) := by
    intro q hq
    have hP : 0 < q.1 * q.2 := by
      have := one_le_of_box hZ hq.1; have := one_le_of_box hZ hq.2; positivity
    have hpre : 0 ≤ ci X c₁ q.1 * ci X c₂ q.2 :=
      mul_nonneg (ci_nonneg X c₁ _) (ci_nonneg X c₂ _)
    refine (iLast_mono (hf.g3 hZx) gA hZx hq fun t ht => sA (q, t) ⟨hq, ht⟩).trans ?_
    exact level_gen hx hZ hZx hα hαβ 1 c₃ (0 + c₄) hP hpre
  -- level 2
  have gB : Good (zR X) (x X) (Icc (zR X) (x X)) (fun p : ℝ × ℝ =>
      lev X α β 2 (0 + c₄ + c₃) (p.1 * p.2) (ci X c₁ p.1 * ci X c₂ p.2)) := by
    refine ⟨measurable_lev X α β 2 _ (measurable_fst.mul measurable_snd)
      (((measurable_ci X c₁).comp measurable_fst).mul ((measurable_ci X c₂).comp measurable_snd)),
      (Real.log (x X) / 300) ^ 2, fun b hb t ht => ?_⟩
    have h1 := one_le_of_box hZ hb; have h3 := one_le_of_box hZ ht
    refine lev_abs_le X hx α β 2 _ ?_ ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ _ := by gcongr
    · exact (pre_bounds X (ci_bounds X c₁ _) (ci_bounds X c₂ _)).1
    · exact (pre_bounds X (ci_bounds X c₁ _) (ci_bounds X c₂ _)).2
  have sC : ∀ t ∈ Icc (zR X) (x X), l1 (zR X) (x X) f t ≤
      lev X α β 3 (0 + c₄ + c₃ + c₂) t (ci X c₁ t) := by
    intro t ht
    have hP : 0 < t := by have := one_le_of_box hZ ht; linarith
    refine (iLast_mono (hf.g2 hZx) gB hZx ht fun s hs => sB (t, s) ⟨ht, hs⟩).trans ?_
    exact level_gen hx hZ hZx hα hαβ 2 c₂ (0 + c₄ + c₃) hP (ci_nonneg X c₁ t)
  -- level 1
  have hii : IntervalIntegrable (fun t => lev X α β 3 (0 + c₄ + c₃ + c₂) t (ci X c₁ t)) volume
      (zR X) (x X) :=
    ii_of_bdd (M := (Real.log (x X) / 300) ^ 3) (measurable_lev X α β 3 _ measurable_id
      (measurable_ci X c₁)) hZx fun t ht =>
        lev_abs_le X hx α β 3 _ (one_le_of_box hZ ht) (ci_nonneg X c₁ t) (ci_le_one X c₁ t)
  rw [N4_eq]
  refine (intervalIntegral.integral_mono_on hZx (hf.g1 hZx) hii sC).trans ?_
  have e : ∀ t, lev X α β 3 (0 + c₄ + c₃ + c₂) t (ci X c₁ t) =
      lev X α β 3 (0 + c₄ + c₃ + c₂) (1 * t) (1 * ci X c₁ t) := fun t => by rw [one_mul, one_mul]
  simp only [e]
  exact level_gen hx hZ hZx hα hαβ 3 c₁ (0 + c₄ + c₃ + c₂) one_pos zero_le_one

lemma lev_four (X : ℕ) (α β S : ℝ) : lev X α β 4 S 1 1 =
    (Real.log (x X) / 300) ^ 4 * (Fk 4 (wl X β - S) - Fk 4 (wl X α - S)) := by
  simp [lev]

end DsA1

end

end Goldbach
