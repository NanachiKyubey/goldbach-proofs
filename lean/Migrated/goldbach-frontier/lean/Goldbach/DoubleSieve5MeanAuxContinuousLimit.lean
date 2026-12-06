import Goldbach.DoubleSieve5MeanAuxContinuous
import Goldbach.DoubleSieve5ProfilesAuxRegular

/-! Uniform continuous means on the scale of the two extended supports. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory DS5Plan DS5Profile
open scoped Classical

noncomputable section

private theorem relativeSlice_measurable {k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : Measurable F) : Measurable (fun z => relativeSlice z F) := by
  let S : Set (ℝ × (Fin k → ℝ)) := {p | ∀ i, p.1 ≤ closeAt 1 p.2 i}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin (k + 1), {p : ℝ × (Fin k → ℝ) | p.1 ≤ closeAt 1 p.2 i} by ext p; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_fst ((closeAt_measurable 1 i).comp measurable_snd)
  let K (p : ℝ × (Fin k → ℝ)) := F (closeAt 1 p.2) / ∏ i, closeAt 1 p.2 i
  have hK : Measurable K := (hF.comp ((measurable_pi_iff.mpr (closeAt_measurable 1)).comp measurable_snd)).div
    (Finset.measurable_prod univ fun i _ => (closeAt_measurable 1 i).comp measurable_snd)
  have he : (fun z => relativeSlice z F) = fun z => ∫ y : Fin k → ℝ, S.indicator K (z, y) := by
    funext z
    rw [relativeSlice, ← integral_indicator (measurableSet_cutSlice 1 z)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    rfl
  rw [he]
  exact (hK.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

private theorem relativeSlice_bound {k : ℕ} (hk : 1 ≤ k) {g : Layout} (ht : 1 / 9 ≤ g.cutoff)
    (ht' : g.cutoff ≤ 1 / 7) {B : ℝ} (hB : 0 ≤ B) {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : Measurable F) (hcap : ∀ y, |F y| ≤ B) :
    |relativeSlice g.cutoff F| ≤ 4 * (B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) := by
  have hz : relativeSlice 2 F = 0 := by
    unfold relativeSlice
    have he : cutSlice (k := k) 1 2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hall (i : Fin (k + 1)) : 2 ≤ closeAt 1 y i := hy i
      have hh : closeAt 1 y 0 ≤ ∑ i, closeAt 1 y i :=
        single_le_sum (fun i _ => (by norm_num : (0 : ℝ) ≤ 2).trans (hall i)) (mem_univ _)
      rw [closeAt_sum] at hh
      linarith [hall 0]
    rw [he, setIntegral_empty]
  have hb := relativeSlice_cutoff_error hk ht (u := 2) (by linarith) hB hF hcap
  rw [hz, zero_sub, abs_neg] at hb
  refine hb.trans ?_
  calc _ = (B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) * (2 * (2 - g.cutoff)) := by ring
    _ ≤ (B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) * 4 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := mul_comm _ _

private theorem rpow_log_ratio {x v : ℝ} (hx : 1 < x) (hv : 0 < v) :
    x ^ (Real.log v / Real.log x) = v := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_comm, div_mul_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hv]

private theorem normalized_density_error {k X : ℕ} (hk : 1 ≤ k) {g : Layout}
    (ht : 1 / 9 ≤ g.cutoff) (ht' : g.cutoff ≤ 1 / 7) (hX : 16 ≤ X) (hℓ : 8 ≤ Real.log (x X))
    {v : ℝ} (hv : x X / 16 ≤ v) (hv' : v ≤ 2 * x X)
    {B : ℝ} (hB : 0 ≤ B) {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Measurable F) (hcap : ∀ y, |F y| ≤ B) :
    |relativeSlice (movingCutoff g X / (Real.log v / Real.log (x X))) F / (Real.log v / Real.log (x X)) -
        relativeSlice g.cutoff F| ≤ 48 * (B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) / Real.log (x X) := by
  let ℓ := Real.log (x X)
  let s := Real.log v / ℓ
  let u := movingCutoff g X / s
  let C := B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hl : 0 < ℓ := by dsimp [ℓ]; linarith
  have ht₀ : 0 < g.cutoff := by linarith
  have hs : |s - 1| ≤ 4 / ℓ := log_scaled_close (by omega) hv hv'
  have hhalf : (1 / 2 : ℝ) ≤ s := by
    have h₄ : 4 / ℓ ≤ 1 / 2 := (div_le_iff₀ hl).mpr (by dsimp [ℓ]; linarith)
    linarith [(abs_le.mp hs).1]
  have hs₀ : 0 < s := by linarith
  have hu₀ : g.cutoff ≤ u := by
    have hY : x (Y X) = 2 * x X := by simp [Y, x]
    have hv₀ : 0 < v := (by unfold x; positivity : 0 < x X / 16).trans_le hv
    have hY₀ : 0 < x (Y X) := hv₀.trans_le (hv'.trans_eq hY.symm)
    have hZ : x (Y X) ^ g.cutoff ≤ (sr2Z (Y X) g.cutoff : ℝ) := Nat.le_ceil _
    have hzlog := Real.log_le_log (Real.rpow_pos_of_pos hY₀ _) hZ
    rw [Real.log_rpow hY₀] at hzlog
    have hvlog := Real.log_le_log hv₀ (hv'.trans_eq hY.symm)
    change g.cutoff ≤ movingCutoff g X / s
    apply (le_div_iff₀ hs₀).mpr
    dsimp [s, movingCutoff, ℓ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hvlog ht₀.le).trans hzlog) hl.le
  have hcut := movingCutoff_close (by omega : 1 < X) ht₀
  have hu₁ : u - g.cutoff ≤ 4 / ℓ := by
    have hs' : 1 - s ≤ 4 / ℓ := (le_abs_self _).trans (abs_sub_comm 1 s ▸ hs)
    have h₁ : movingCutoff g X - g.cutoff + g.cutoff * (1 - s) ≤ 2 / ℓ := by
      calc _ ≤ (g.cutoff + 1) / ℓ + g.cutoff * (4 / ℓ) :=
            add_le_add (by linarith [hcut.2]) (mul_le_mul_of_nonneg_left hs' ht₀.le)
        _ = (5 * g.cutoff + 1) / ℓ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hl.le
    rw [show u - g.cutoff = (movingCutoff g X - g.cutoff + g.cutoff * (1 - s)) / s by
      dsimp only [u]; field_simp [hs₀.ne']; ring]
    calc _ ≤ (2 / ℓ) / s := div_le_div_of_nonneg_right h₁ hs₀.le
      _ ≤ (2 / ℓ) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
      _ = _ := by ring
  have hd := relativeSlice_cutoff_error hk ht hu₀ hB hF hcap
  have hdelta : |relativeSlice u F - relativeSlice g.cutoff F| / s ≤ 16 * C / ℓ := by
    refine (div_le_div_of_nonneg_right hd hs₀.le).trans ?_
    rw [show B * 9 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (2 * (u - g.cutoff))) = 2 * C * (u - g.cutoff) by dsimp [C]; ring]
    calc _ ≤ (2 * C * (4 / ℓ)) / s := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu₁ (by positivity)) hs₀.le
      _ ≤ (2 * C * (4 / ℓ)) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
      _ = _ := by ring
  have hinv : |1 / s - 1| ≤ 8 / ℓ := by
    rw [show 1 / s - 1 = (1 - s) / s by field_simp, abs_div, abs_of_pos hs₀, abs_sub_comm 1 s]
    calc _ ≤ (4 / ℓ) / s := div_le_div_of_nonneg_right hs hs₀.le
      _ ≤ (4 / ℓ) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf
      _ = _ := by ring
  change |relativeSlice u F / s - relativeSlice g.cutoff F| ≤ _
  rw [show relativeSlice u F / s - relativeSlice g.cutoff F = (relativeSlice u F - relativeSlice g.cutoff F) / s +
    relativeSlice g.cutoff F * (1 / s - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hs₀, abs_mul]
  have hconst : |relativeSlice g.cutoff F| ≤ 4 * C := relativeSlice_bound hk ht ht' hB hF hcap
  calc _ ≤ 16 * C / ℓ + (4 * C) * (8 / ℓ) :=
        add_le_add hdelta (mul_le_mul hconst hinv (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The continuous composite model has the exact frozen density up to a uniform
absolute error for every physical subinterval within `[X/16,2X]`. -/
theorem signed_continuous_subinterval {k X : ℕ} (hk : 1 ≤ k) {g : Layout}
    (ht : 1 / 9 ≤ g.cutoff) (ht' : g.cutoff ≤ 1 / 7) (hX : 16 ≤ X) (hℓ : 8 ≤ Real.log (x X))
    {a b B : ℝ} (ha : x X / 16 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * x X)
    (hB : 0 ≤ B) {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Measurable F) (hcap : ∀ y, |F y| ≤ B) :
    |signedExponentMass (movingCutoff g X) (Real.log a / Real.log (x X)) (Real.log b / Real.log (x X)) F
        (fun s => Real.log (x X) * x X ^ s) - (b - a) * relativeSlice g.cutoff F| ≤
      96 * (B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)) * x X / Real.log (x X) := by
  let ℓ := Real.log (x X)
  let z := movingCutoff g X
  let a₀ := Real.log a / ℓ
  let b₀ := Real.log b / ℓ
  let W (s : ℝ) := ℓ * x X ^ s
  let C := B * 9 ^ (k + 1) * ((k + 1 : ℕ) : ℝ)
  let Φ (v : ℝ) := relativeSlice (z / (Real.log v / ℓ)) F / (Real.log v / ℓ)
  let d := relativeSlice g.cutoff F
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hℓ₀ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans hx
  have ha₁ : 1 ≤ a := le_trans ((le_div_iff₀ (by norm_num)).mpr (by simpa using (show (16 : ℝ) ≤ x X by
    unfold x; exact_mod_cast hX))) ha
  have ha_nat : 0 < a := zero_lt_one.trans_le ha₁
  have hz : 0 < z := (by linarith : 0 < g.cutoff).trans_le (movingCutoff_close (by omega) (by linarith)).1
  have ha₀ : 0 ≤ a₀ := div_nonneg (Real.log_nonneg ha₁) hℓ₀.le
  have hmono := Real.strictMono_rpow_of_base_gt_one hx
  have hc₀ : x X ^ a₀ = a := rpow_log_ratio hx ha_nat
  have hc₁ : x X ^ b₀ = b := rpow_log_ratio hx (ha_nat.trans_le hab)
  have hCw (s : ℝ) (hs : s ∈ Set.Ioc a₀ b₀) : |W s| ≤ ℓ * (2 * x X) := by
    dsimp only [W]
    rw [abs_of_nonneg (mul_nonneg hℓ₀.le (Real.rpow_nonneg hx₀.le _))]
    exact mul_le_mul_of_nonneg_left (((hmono.monotone hs.2).trans_eq hc₁).trans hb) hℓ₀.le
  have hW : Measurable W := measurable_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hx₀.ne')).measurable
  have heq : signedExponentMass z a₀ b₀ F W = ∫ v in Set.Ioc a b, Φ v := by
    rw [signedExponentMass_coarea hz ha₀ hF hcap hW hCw]
    have hc : Continuous (fun s : ℝ => x X ^ s) := continuous_const.rpow continuous_id (fun _ => Or.inl hx₀.ne')
    have hder (s : ℝ) : HasDerivAt (fun q : ℝ => x X ^ q) (ℓ * x X ^ s) s := by
      simpa only [ℓ, id_eq, mul_one] using (hasDerivAt_id s).const_rpow hx₀
    rw [← hc₀, ← hc₁, ← hc.image_Ioc_of_strictMono hmono,
      integral_image_eq_integral_abs_deriv_smul (f := fun s : ℝ => x X ^ s) measurableSet_Ioc
        (fun s _ => (hder s).hasDerivWithinAt) hmono.injective.injOn Φ]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change W s / s * relativeSlice (z / s) F = |ℓ * x X ^ s| • Φ (x X ^ s)
    rw [abs_of_pos (mul_pos hℓ₀ (Real.rpow_pos_of_pos hx₀ _)), smul_eq_mul]
    have hr : Real.log (x X ^ s) / ℓ = s := by
      rw [Real.log_rpow hx₀]
      exact mul_div_cancel_right₀ _ hℓ₀.ne'
    dsimp only [Φ, W]
    rw [hr]
    ring
  have hφm : Measurable Φ := (relativeSlice_measurable hF |>.comp
    (measurable_const.div (Real.measurable_log.div_const _))).div (Real.measurable_log.div_const _)
  have hnorm (v : ℝ) (hv : v ∈ Set.Ioc a b) : |Φ v - d| ≤ 48 * C / ℓ :=
    normalized_density_error hk ht ht' hX hℓ (ha.trans hv.1.le) (hv.2.trans hb) hB hF hcap
  have hi : IntegrableOn Φ (Set.Ioc a b) := by
    refine Measure.integrableOn_of_bounded (M := 48 * C / ℓ + |d|) (by simp) hφm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, show Φ v = (Φ v - d) + d by ring]
    exact (abs_add_le _ _).trans (add_le_add (hnorm v hv) le_rfl)
  have hconst : IntegrableOn (fun _ : ℝ => d) (Set.Ioc a b) := integrableOn_const (by simp)
  have hh : (∫ _v in Set.Ioc a b, d) = (b - a) * d := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  change |signedExponentMass z a₀ b₀ F W - (b - a) * d| ≤ _
  rw [heq, ← hh, ← integral_sub hi hconst]
  have hnorm' (v : ℝ) (hv : v ∈ Set.Ioc a b) : ‖Φ v - d‖ ≤ 48 * C / ℓ := by
    simpa only [Real.norm_eq_abs] using hnorm v hv
  have hfinite : (volume : Measure ℝ) (Set.Ioc a b) < ⊤ := by simp [Real.volume_Ioc]
  have h := norm_setIntegral_le_of_norm_le_const hfinite hnorm'
  rw [Real.norm_eq_abs, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  refine h.trans ?_
  calc _ ≤ (48 * C / ℓ) * (2 * x X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end

end Goldbach.DS5Mean
