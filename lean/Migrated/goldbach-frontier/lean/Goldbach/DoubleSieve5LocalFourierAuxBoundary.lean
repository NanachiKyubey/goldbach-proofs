import Goldbach.DoubleSieve5LocalFourierAuxSide
import Goldbach.DoubleSieve5LocalFourierAuxMellin

/-! The boundary-strip error between a sharp and an integer-exact smoothed product cutoff. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset MeasureTheory Set DS5Plan
open scoped Classical

noncomputable section

/-- A test that vanishes off the two unit-width product strips occupies at most a
constant times the dyad length divided by X in any continuous coordinate. -/
theorem continuousSide_boundary_le (X d v : ℕ) (hX : 3 ≤ X) (hd : 0 < d)
    {D : ℝ} (hD : 1 ≤ D) (cut : Set ℝ) (hcut : MeasurableSet cut) (useLog : Bool)
    (l r c : ℝ) (hl : x X / 16 ≤ l - 1) (hr : x X / 16 ≤ r - 1)
    (f : ℝ → ℂ) (hfm : Measurable f) (hf : ∀ y, ‖f y‖ ≤ 1)
    (hfzero : ∀ y ∉ Icc (l - 1) (l + 1) ∪ Icc (r - 1) (r + 1), f y = 0) :
    ‖continuousSide X d v D cut useLog (fun u => f (c * u))‖ ≤
      128 * (D / d) * L X / x X := by
  let J := Ico D (min (2 * D) (x (Y X))) ∩ cut
  let S := Icc (l - 1) (l + 1) ∪ Icc (r - 1) (r + 1)
  let P := (fun u : ℝ => c * u) ⁻¹' S
  let J' := J ∩ P
  have hJ : MeasurableSet J := measurableSet_Ico.inter hcut
  have hP : MeasurableSet P := (measurable_const.mul measurable_id) (measurableSet_Icc.union measurableSet_Icc)
  have hJ' : MeasurableSet J' := hJ.inter hP
  have hXp : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hLp : 0 ≤ L X := zero_le_one.trans (smooth_height_le_log X hX)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let g (u : ℝ) := smooth useLog u * f (c * u)
  have hfg : P.indicator g = g := by
    funext u
    by_cases hu : u ∈ P
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu]
      exact (mul_eq_zero_of_right (smooth useLog u) (hfzero (c * u) hu)).symm
  have hI : (∫ u in J, g u) = ∫ u in J', g u := by
    rw [← setIntegral_indicator hP, hfg]
  unfold continuousSide
  change ‖((Nat.totient v : ℝ) / ((v : ℝ) * d) : ℝ) * (∫ u in J, g u)‖ ≤ _
  rw [hI]
  by_cases hj : J'.Nonempty
  · obtain ⟨u, hu⟩ := hj
    have huJ : u ∈ J := hu.1
    have huP : c * u ∈ S := hu.2
    have hu₀ : 0 < u := hD'.trans_le huJ.1.1
    have hu₂ : u ≤ 2 * D := huJ.1.2.le.trans (min_le_left ..)
    have hcu : x X / 16 ≤ c * u := huP.elim (fun hl' => hl.trans hl'.1) (fun hr' => hr.trans hr'.1)
    have hc : 0 < c := pos_of_mul_pos_left ((by positivity : 0 < x X / 16).trans_le hcu) hu₀.le
    have hxDc : x X ≤ 32 * D * c := by
      have h₂ := mul_le_mul_of_nonneg_left hu₂ hc.le
      linarith
    have hre : P = Icc ((l - 1) / c) ((l + 1) / c) ∪ Icc ((r - 1) / c) ((r + 1) / c) := by
      ext w
      simp only [P, S, Set.mem_preimage, Set.mem_union, Set.mem_Icc, div_le_iff₀ hc, le_div_iff₀ hc, mul_comm w c]
    have hvol : volume J' ≤ ENNReal.ofReal (4 / c) := calc
      _ ≤ volume P := measure_mono inter_subset_right
      _ ≤ volume (Icc ((l - 1) / c) ((l + 1) / c)) + volume (Icc ((r - 1) / c) ((r + 1) / c)) := by
        rw [hre]
        exact measure_union_le _ _
      _ = _ := by
        rw [Real.volume_Icc, Real.volume_Icc,
          show (l + 1) / c - (l - 1) / c = 2 / c by ring,
          show (r + 1) / c - (r - 1) / c = 2 / c by ring,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    have hφ : (Nat.totient v : ℝ) / ((v : ℝ) * d) ≤ 1 / (d : ℝ) := by
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hdR.le
      by_cases hv : v = 0
      · simp [hv]
      exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hv)).mpr (by exact_mod_cast Nat.totient_le v)
    let : IsFiniteMeasure (volume.restrict J') := isFiniteMeasure_restrict.mpr
      (hvol.trans_lt ENNReal.ofReal_lt_top).ne
    have hvolR : volume.real J' ≤ 128 * D / x X := calc
      _ ≤ 4 / c := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
      _ ≤ _ := by
        apply (div_le_div_iff₀ hc hXp).mpr
        linarith
    have hgi : IntegrableOn g J' :=
      ((smooth_integrable_box_side X hD' cut useLog).mono_set inter_subset_left).mul_bdd
        (hfm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable (.of_forall fun u => hf (c * u))
    have hInt : ‖∫ u in J', g u‖ ≤ (128 * D / x X) * L X := calc
      _ ≤ ∫ u in J', ‖g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _u : ℝ in J', L X := by
        refine setIntegral_mono_on hgi.norm (integrable_const _) hJ' fun w hw => ?_
        have hwJ : w ∈ J := hw.1
        rw [show g w = smooth useLog w * f (c * w) from rfl, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hf (c * w))).trans
          (smooth_weight_le X useLog (hD.trans hwJ.1.1) (hwJ.1.2.le.trans (min_le_right ..)))
      _ = volume.real J' * L X := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hvolR hLp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1 / (d : ℝ)) * ((128 * D / x X) * L X) := mul_le_mul hφ hInt (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hj, setIntegral_empty, mul_zero, norm_zero]
    positivity

/-- For a test that vanishes on integer products, every surviving term has a continuous
coordinate. This gives the boundary-strip saving for the centered product. -/
theorem centeredPrincipal_boundary_le (X : ℕ) (hX : 3 ≤ X) (q : ℕ) [NeZero q]
    (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ) (hd : d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q)
    {K B : ℝ} (hb : FixedBox X b K) (hB : 0 ≤ B) (hc : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ B)
    (l r : ℝ) (hl : x X / 16 ≤ l - 1) (hr : x X / 16 ≤ r - 1)
    (f : ℝ → ℂ) (hfm : Measurable f) (hf : ∀ y, ‖f y‖ ≤ 1)
    (hfN : ∀ n : ℕ, 0 < n → f n = 0)
    (hfzero : ∀ y ∉ Icc (l - 1) (l + 1) ∪ Icc (r - 1) (r + 1), f y = 0) :
    ‖centeredPrincipal X q { b with productCut := Set.univ } d f‖ ≤
      1280 * K * B * L X ^ 2 / (d.1 * d.2.1 * d.2.2 : ℕ) := by
  obtain ⟨hshort, hleft, hright, _, hsc, _, ⟨lv, rv, hv⟩, ⟨lw, rw', hw⟩, _⟩ := hb
  have hd₀ := Nat.pos_of_dvd_of_pos hd.1 (NeZero.pos q)
  have hd₁ := Nat.pos_of_dvd_of_pos hd.2.1 (NeZero.pos q)
  have hd₂ := Nat.pos_of_dvd_of_pos hd.2.2 (NeZero.pos q)
  have hd₀R : 0 < (d.1 : ℝ) := by exact_mod_cast hd₀
  have hd₁R : 0 < (d.2.1 : ℝ) := by exact_mod_cast hd₁
  have hd₂R : 0 < (d.2.2 : ℝ) := by exact_mod_cast hd₂
  have hXp : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hLp : 0 ≤ L X := zero_le_one.trans (smooth_height_le_log X hX)
  have hvMeas := hv ▸ (measurableSet_Ioc : MeasurableSet (Set.Ioc lv rv))
  have hwMeas := hw ▸ (measurableSet_Ioc : MeasurableSet (Set.Ioc lw rw'))
  let A₁ := atomicSide X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog
  let A₂ := atomicSide X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog
  let C₁ := continuousSide X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog
  let C₂ := continuousSide X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog
  let E₁ := smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1)
  let E₂ := smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2)
  let S := maskedAtoms X d.1 (q / d.1) b.short b.nCut
  let V := 640 * (b.left / d.2.1) * (b.right / d.2.2) * L X ^ 2 / x X
  have hpos {n d v : ℕ} {D : ℝ} {cut : Set ℝ} (hn : n ∈ maskedAtoms X d v D cut) : 0 < n :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
  have hside (n : ℕ) (hn : n ∈ S) :
      ‖E₁ (fun u => E₂ (fun v => f ((n : ℝ) * u * v)))‖ ≤ V := by
    let F (uv : ℝ × ℝ) := f ((n : ℝ) * uv.1 * uv.2)
    have hFm : Measurable F := hfm.comp ((measurable_fst.const_mul _).mul measurable_snd)
    have hFb (uv : ℝ × ℝ) : ‖F uv‖ ≤ 1 := hf _
    have hA : A₁ (fun u => A₂ (fun v => F (u,v))) = 0 := by
      unfold A₁ A₂ atomicSide
      apply Finset.sum_eq_zero fun u hu => ?_
      have h := Finset.sum_eq_zero (s := maskedAtoms X d.2.2 (q / d.2.2) b.right b.wCut)
        (f := fun v => smooth b.rightLog v * F ((u : ℝ), v)) fun v hv => ?_
      · dsimp only
        rw [h, mul_zero]
      · have hf' := hfN (n * u * v) (Nat.mul_pos (Nat.mul_pos (hpos hn) (hpos hu)) (hpos hv))
        simp only [Nat.cast_mul] at hf'
        simp only [F, hf', mul_zero]
    have h₁ (v : ℝ) : ‖C₁ (fun u => F (u,v))‖ ≤ 128 * (b.left / d.2.1) * L X / x X := by
      simpa only [C₁, F, mul_right_comm (n : ℝ)] using
        continuousSide_boundary_le X d.2.1 (q / d.2.1) hX hd₁ hleft b.vCut hvMeas b.leftLog l r
          ((n : ℝ) * v) hl hr f hfm hf hfzero
    have h₂ (u : ℝ) : ‖C₂ (fun v => F (u,v))‖ ≤ 128 * (b.right / d.2.2) * L X / x X :=
      continuousSide_boundary_le X d.2.2 (q / d.2.2) hX hd₂ hright b.wCut hwMeas b.rightLog l r
        ((n : ℝ) * u) hl hr f hfm hf hfzero
    have hEq : -E₁ (fun u => E₂ (fun v => F (u,v))) =
        A₁ (fun u => C₂ (fun v => F (u,v))) + E₂ (fun v => C₁ (fun u => F (u,v))) := by
      have he : A₁ (fun u => A₂ (fun v => F (u,v))) - E₁ (fun u => E₂ (fun v => F (u,v))) =
          A₁ (fun u => C₂ (fun v => F (u,v))) + E₂ (fun v => C₁ (fun u => F (u,v))) :=
        mixed_side_eq X d.2.1 (q / d.2.1) d.2.2 (q / d.2.2) (zero_lt_one.trans_le hleft)
          (zero_lt_one.trans_le hright) b.vCut b.wCut hwMeas b.leftLog b.rightLog F hFm hFb
      simpa only [hA, zero_sub] using he
    change ‖E₁ (fun u => E₂ (fun v => F (u,v)))‖ ≤ V
    rw [← norm_neg, hEq]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ (2 * (b.left / d.2.1) * L X) * (128 * (b.right / d.2.2) * L X / x X) +
          (3 * (b.right / d.2.2) * L X) * (128 * (b.left / d.2.1) * L X / x X) := by
        apply add_le_add
        · exact atomicSide_norm_le X d.2.1 (q / d.2.1) hX hleft hd₁ b.vCut b.leftLog _ h₂
        · have hCm : Measurable (fun v => C₁ (fun u => F (u,v))) :=
            continuousSide_right_measurable X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog hFm
          exact (smoothError_norm_le X d.2.2 (q / d.2.2) (zero_lt_one.trans_le hright) b.wCut hwMeas
            b.rightLog _ hCm h₁).trans (mul_le_mul_of_nonneg_right
              (smoothSideVariation_div_le X d.2.2 (q / d.2.2) hX hright hd₂ b.wCut hwMeas b.rightLog)
              (by positivity))
      _ = V := by dsimp [V]; ring
  unfold centeredPrincipal
  simp only [Set.mem_univ, if_true, ← sum_filter]
  change ‖∑ n ∈ S, b.c n * E₁ (fun u => E₂ (fun v => f ((n : ℝ) * u * v)))‖ ≤ _
  calc
    _ ≤ ∑ n ∈ S, ‖b.c n * E₁ (fun u => E₂ (fun v => f ((n : ℝ) * u * v)))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, B * V := Finset.sum_le_sum fun n hn => by
      rw [norm_mul]
      exact mul_le_mul (hc n (Finset.mem_filter.mp hn).1) (hside n hn) (norm_nonneg _) hB
    _ = (S.card : ℝ) * (B * V) := by simp
    _ ≤ (2 * (b.short / d.1)) * (B * V) :=
      mul_le_mul_of_nonneg_right (maskedAtoms_card_le X _ _ (zero_le_one.trans hshort) hd₀ _) (by positivity)
    _ = (1280 * B * L X ^ 2) * (b.short * b.left * b.right) /
        (x X * ((d.1 * d.2.1 * d.2.2 : ℕ) : ℝ)) := by
      dsimp [V]
      push_cast
      field_simp <;> ring
    _ ≤ (1280 * B * L X ^ 2) * (K * x X) / _ := by gcongr
    _ = _ := by field_simp

end

end Goldbach.DoubleSieve5LocalFourier
