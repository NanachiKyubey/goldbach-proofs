import Goldbach.DoubleSieveProfileIH
import Goldbach.DoubleSieve2Defs

/-! # Double sieve 2 · A2m: averaging operators on the unit interval (Lemma R4)

`Mg g ψ v = ∫_0^1 g(s) ψ(v+s) ds` for a weight `0 ≤ g ≤ 1` and a bounded measurable `ψ`.
These operators commute (Fubini). With `U = Mg 1`, `Uk k = U^k` and the weight `s`:
`U^{k+1}(v ψ)(v) = v U^{k+1} ψ(v) + (k+1) Mg s (U^k ψ)(v)` (`moment`), which is the symmetry
`k ∫ φ(S) s_i = ∫ φ(S) S` of Lemma R4 in iterated form. -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace Ds2Am

open DsA1

/-- Measurable and globally bounded. -/
def Bdm (ψ : ℝ → ℝ) : Prop := Measurable ψ ∧ ∃ C : ℝ, ∀ v, |ψ v| ≤ C

/-- A weight: measurable with values in `[0, 1]`. -/
def Wt (g : ℝ → ℝ) : Prop := Measurable g ∧ ∀ s, 0 ≤ g s ∧ g s ≤ 1

/-- `∫_0^1 g(s) ψ(v+s) ds`. -/
def Mg (g ψ : ℝ → ℝ) (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, g s * ψ (v + s)

/-- The constant weight. -/
def one : ℝ → ℝ := fun _ => 1

/-- The weight `s`, clamped to `[0, 1]`. -/
def idc (s : ℝ) : ℝ := max 0 (min s 1)

lemma wt_one : Wt one := ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

lemma wt_idc : Wt idc :=
  ⟨measurable_const.max (measurable_id.min measurable_const),
    fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩

variable {g h ψ χ : ℝ → ℝ}

lemma Bdm.const_mul (hψ : Bdm ψ) (r : ℝ) : Bdm (fun v => r * ψ v) := by
  obtain ⟨hm, C, hC⟩ := hψ
  refine ⟨measurable_const.mul hm, |r| * C, fun v => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC v) (abs_nonneg _)

lemma Bdm.add (hψ : Bdm ψ) (hχ : Bdm χ) : Bdm (fun v => ψ v + χ v) := by
  obtain ⟨hm, C, hC⟩ := hψ
  obtain ⟨hm', C', hC'⟩ := hχ
  exact ⟨hm.add hm', C + C', fun v => (abs_add_le _ _).trans (add_le_add (hC v) (hC' v))⟩

lemma mg_ii (hg : Wt g) (hψ : Bdm ψ) (v : ℝ) :
    IntervalIntegrable (fun s => g s * ψ (v + s)) volume 0 1 := by
  obtain ⟨hm, C, hC⟩ := hψ
  refine ii_of_bdd (M := C) (hg.1.mul (hm.comp (measurable_const.add measurable_id)))
    zero_le_one fun s _ => ?_
  rw [abs_mul, abs_of_nonneg (hg.2 s).1]
  calc g s * |ψ (v + s)| ≤ 1 * C := mul_le_mul (hg.2 s).2 (hC _) (abs_nonneg _) zero_le_one
    _ = C := one_mul C

lemma mg_meas (hg : Wt g) (hψ : Bdm ψ) : Measurable (Mg g ψ) := by
  have hF : Measurable (fun p : ℝ × ℝ => g p.2 * ψ (p.1 + p.2)) :=
    (hg.1.comp measurable_snd).mul (hψ.1.comp (measurable_fst.add measurable_snd))
  exact measurable_iLast (A := 0) (B := 1) hF

lemma mg_abs_le (hg : Wt g) {C : ℝ} (hC : ∀ v, |ψ v| ≤ C) (v : ℝ) : |Mg g ψ v| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun s => g s * ψ (v + s)) (C := C) (fun s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.2 s).1]
      calc g s * |ψ (v + s)| ≤ 1 * C := mul_le_mul (hg.2 s).2 (hC _) (abs_nonneg _) zero_le_one
        _ = C := one_mul C)
  simpa [Mg] using h

lemma mg_bdm (hg : Wt g) (hψ : Bdm ψ) : Bdm (Mg g ψ) :=
  ⟨mg_meas hg hψ, hψ.2.choose, fun v => mg_abs_le hg hψ.2.choose_spec v⟩

lemma mg_mono (hg : Wt g) (hψ : Bdm ψ) (hχ : Bdm χ) (hle : ∀ v, ψ v ≤ χ v) (v : ℝ) :
    Mg g ψ v ≤ Mg g χ v :=
  intervalIntegral.integral_mono_on zero_le_one (mg_ii hg hψ v) (mg_ii hg hχ v)
    fun s _ => mul_le_mul_of_nonneg_left (hle _) (hg.2 s).1

lemma mg_nonneg (hg : Wt g) (h0 : ∀ v, 0 ≤ ψ v) (v : ℝ) : 0 ≤ Mg g ψ v :=
  intervalIntegral.integral_nonneg zero_le_one fun s _ => mul_nonneg (hg.2 s).1 (h0 _)

lemma mg_const_mul (g ψ : ℝ → ℝ) (r v : ℝ) : Mg g (fun w => r * ψ w) v = r * Mg g ψ v := by
  unfold Mg
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => by ring

lemma mg_add (hg : Wt g) (hψ : Bdm ψ) (hχ : Bdm χ) (v : ℝ) :
    Mg g (fun w => ψ w + χ w) v = Mg g ψ v + Mg g χ v := by
  unfold Mg
  rw [← intervalIntegral.integral_add (mg_ii hg hψ v) (mg_ii hg hχ v)]
  exact intervalIntegral.integral_congr fun s _ => by ring

/-- The operators commute (Fubini). -/
lemma mg_comm (hg : Wt g) (hh : Wt h) (hψ : Bdm ψ) (v : ℝ) :
    Mg g (Mg h ψ) v = Mg h (Mg g ψ) v := by
  obtain ⟨hm, C, hC⟩ := hψ
  have e1 : ∀ s, g s * Mg h ψ (v + s) = ∫ r in (0 : ℝ)..1, g s * (h r * ψ (v + s + r)) :=
    fun s => (intervalIntegral.integral_const_mul _ _).symm
  have e2 : ∀ r, h r * Mg g ψ (v + r) = ∫ s in (0 : ℝ)..1, g s * (h r * ψ (v + s + r)) := by
    intro r
    unfold Mg
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show h r * (g s * ψ (v + r + s)) = g s * (h r * ψ (v + s + r))
    rw [add_right_comm v r s]; ring
  have hF : Measurable (fun p : ℝ × ℝ => g p.1 * (h p.2 * ψ (v + p.1 + p.2))) :=
    (hg.1.comp measurable_fst).mul ((hh.1.comp measurable_snd).mul
      (hm.comp ((measurable_const.add measurable_fst).add measurable_snd)))
  have hint : Integrable (Function.uncurry fun s r => g s * (h r * ψ (v + s + r)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => ?_)
    show ‖g p.1 * (h p.2 * ψ (v + p.1 + p.2))‖ ≤ C
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg.2 _).1, abs_of_nonneg (hh.2 _).1]
    calc g p.1 * (h p.2 * |ψ (v + p.1 + p.2)|) ≤ 1 * (1 * C) :=
          mul_le_mul (hg.2 _).2 (mul_le_mul (hh.2 _).2 (hC _) (abs_nonneg _) zero_le_one)
            (mul_nonneg (hh.2 _).1 (abs_nonneg _)) zero_le_one
      _ = C := by ring
  calc Mg g (Mg h ψ) v = ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, g s * (h r * ψ (v + s + r)) := by
        show (∫ s in (0 : ℝ)..1, g s * Mg h ψ (v + s)) = _
        simp only [e1]
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ r in Ioc (0 : ℝ) 1, g s * (h r * ψ (v + s + r)) := by
        simp only [intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ r in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, g s * (h r * ψ (v + s + r)) :=
        integral_integral_swap hint
    _ = ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g s * (h r * ψ (v + s + r)) := by
        simp only [intervalIntegral.integral_of_le zero_le_one]
    _ = Mg h (Mg g ψ) v := by
        symm
        show (∫ r in (0 : ℝ)..1, h r * Mg g ψ (v + r)) = _
        simp only [e2]

/-- A small weight gives a small average. -/
lemma mg_le_of_weight (hg : Wt g) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hsupp : ∀ s, s < 1 - ε → g s = 0) (h0 : ∀ v, 0 ≤ ψ v) (hle : ∀ v, ψ v ≤ C) (hψ : Bdm ψ)
    (v : ℝ) : Mg g ψ v ≤ ε * C := by
  rcases le_or_gt 1 ε with h1 | h1
  · have hb : Mg g ψ v ≤ C := by
      have := mg_abs_le hg (C := C) (fun w => by rw [abs_of_nonneg (h0 w)]; exact hle w) v
      exact (le_abs_self _).trans this
    nlinarith
  · unfold Mg
    have hii := mg_ii hg hψ v
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 - ε) (c := 1)
      (hii.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl (by linarith)))
      (hii.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (by linarith) le_rfl))
    have hz : ∫ s in (0 : ℝ)..(1 - ε), g s * ψ (v + s) = 0 := by
      have : ∀ s ∈ Ioo (0 : ℝ) (1 - ε), g s * ψ (v + s) = 0 := fun s hs => by
        rw [hsupp s hs.2, zero_mul]
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo this]
      simp
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - ε) (b := 1)
      (f := fun s => g s * ψ (v + s)) (C := C) (fun s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.2 s).1, abs_of_nonneg (h0 _)]
        calc g s * ψ (v + s) ≤ 1 * C := mul_le_mul (hg.2 s).2 (hle _) (h0 _) zero_le_one
          _ = C := one_mul C)
    rw [← hsplit, hz, zero_add]
    have e : |(1 : ℝ) - (1 - ε)| = ε := by rw [show (1 : ℝ) - (1 - ε) = ε by ring, abs_of_nonneg hε]
    rw [e, Real.norm_eq_abs] at hb
    linarith [le_abs_self (∫ s in (1 - ε)..1, g s * ψ (v + s))]

end Ds2Am

end

end Goldbach
