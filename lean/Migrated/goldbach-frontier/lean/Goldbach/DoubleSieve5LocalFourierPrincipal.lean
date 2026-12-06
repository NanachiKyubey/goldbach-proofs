import Goldbach.DoubleSieve5LocalFourier
import Goldbach.DoubleSieve5LocalFourierContinuous
import Goldbach.DoubleSieve5LocalFourierAuxUncut
import Goldbach.DoubleSieve5LocalFourierAuxCutoffBounds
import Goldbach.DoubleSieve5LocalFourierAuxEndpoint
import Goldbach.DoubleSieve5LocalFourierAuxBoundary

/-! The two principal estimates in the original frozen chart and interval conventions. -/

namespace Goldbach

open Finset MeasureTheory Set DS5Plan
open scoped Classical FourierTransform SchwartzMap

noncomputable section

namespace DoubleSieve5LocalFourier

private theorem cutoff_mass_bounds (η : ℝ) (hη : 0 < η) :
    ∃ C T : ℝ, 0 < C ∧ 0 ≤ T ∧ ∀ (X : ℕ) (l r : ℝ) (hXp : 0 < x X),
      32 ≤ X → x X / 8 ≤ l → r ≤ 2 * x X → l ≤ r →
      let ψ := productLogCutoff (x X) l r hXp
      (∫ u, ‖𝓕 ψ u‖) ≤ C * x X ^ η ∧
      (∫ u in (Icc (-(x X ^ (2 : ℕ))) (x X ^ (2 : ℕ)))ᶜ, ‖𝓕 ψ u‖) ≤
        T / x X ^ (6 : ℕ) := by
  obtain ⟨C, hC, hn⟩ := logIntervalCutoff_integral_norm
  obtain ⟨T, hT, ht⟩ := logIntervalCutoff_integral_tail 6 (by decide)
  obtain ⟨B, hB, hL⟩ := height_subpower η hη
  refine ⟨(98 + 2 * Real.log 100 + C) * B, T * 100 ^ (6 : ℕ), by positivity, by positivity,
    fun X l r hXp hX hl hr hlr => ?_⟩
  have hx : 32 ≤ x X := by unfold x; exact_mod_cast hX
  have hX₃ : 3 ≤ X := by omega
  obtain ⟨hlog, hlen⟩ := productLogCutoff_length hx hl hr hlr
  let s := productLogRadius (x X)
  have hs : 0 < s := productLogRadius_pos hXp
  have hInv : s⁻¹ = 100 * x X := by simp [s, productLogRadius]
  have hs₁ : s ≤ 1 := by
    dsimp [s, productLogRadius]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hL₁ := smooth_height_le_log X hX₃
  have hlogX : Real.log (x X) ≤ L X := by
    unfold L
    rw [Real.log_mul (by norm_num) hXp.ne']
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hls := hn s _ _ hs hs₁ hlog
  have hts := ht s (Real.log (halfInteger l / x X)) (Real.log (halfInteger r / x X)) (x X ^ (2 : ℕ))
    hs hlog (by positivity)
  constructor
  · calc
      _ ≤ 2 * (Real.log (halfInteger r / x X) - Real.log (halfInteger l / x X)) + 2 * Real.log s⁻¹ + C := by
        simpa only [SchwartzMap.fourier_coe, productLogCutoff] using hls
      _ ≤ 96 + 2 * Real.log 100 + 2 * L X + C := by
        rw [hInv, Real.log_mul (by norm_num) hXp.ne']
        linarith
      _ ≤ (98 + 2 * Real.log 100 + C) * L X := by
        have hnonneg : 0 ≤ 96 + 2 * Real.log 100 + C := by positivity
        nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hL₁)]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hL X hX₃) (by positivity)
  · have hsprod : s * x X ^ (2 : ℕ) = x X / 100 := by
      dsimp [s, productLogRadius]
      field_simp
    rw [hsprod, div_pow] at hts
    simpa only [SchwartzMap.fourier_coe, productLogCutoff, div_div_eq_mul_div, mul_comm T] using hts

private theorem uncut_congr_pos (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (hleft : 0 < b.left) (hright : 0 < b.right) (hv : MeasurableSet b.vCut) (hw : MeasurableSet b.wCut)
    {f g : ℝ → ℂ} (hfg : ∀ y > 0, f y = g y) :
    centeredPrincipal X q { b with productCut := Set.univ } d f =
      centeredPrincipal X q { b with productCut := Set.univ } d g := by
  simp only [centeredPrincipal, Set.mem_univ, if_true]
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs
  · congr 1
    have hn' : 0 < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    apply smoothError_congr_pos X _ _ hleft _ hv
    intro u hu
    apply smoothError_congr_pos X _ _ hright _ hw
    exact fun v hv => hfg _ (mul_pos (mul_pos hn' hu) hv)
  · rfl

private theorem cutoff_test_comparison (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (hp₀ : b.productCut = Ioc (α := ℝ) 0 0) (t : ℝ) :
    centeredPrincipal X q b d (fun y => DS5Plan.mellin (y / x X) t) = 0 := by
  simp [centeredPrincipal, hp₀, smoothError]

private theorem sqrt_principal_scale_lower (X : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (K : ℝ) (hK : 1 ≤ K) (hX : 0 < x X)
    (hD : 0 < d.1 * d.2.1 * d.2.2) (hscale : b.short * b.left * b.right ≤ K * x X)
    (hd₀ : (d.1 : ℝ) ≤ 2 * b.short) (hd₁ : (d.2.1 : ℝ) ≤ 2 * b.left) (hd₂ : (d.2.2 : ℝ) ≤ 2 * b.right) :
    1 ≤ (16 * K) * Real.sqrt ((x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * (b.short / d.1)) := by
  let D := d.1 * d.2.1 * d.2.2
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  have hhD : 0 < d.1 * d.2.1 := Nat.pos_of_mul_pos_right hD
  have hD₀ : 0 < (d.1 : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right hhD
  have hD₁ : 0 < (d.2.1 : ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_left hhD
  have hD₂ : 0 < (d.2.2 : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left hD
  have hshort : 0 ≤ b.short := by linarith
  have hleft : 0 ≤ b.left := by linarith
  have hDk : (D : ℝ) ≤ (8 * K) * x X := calc
    _ = (d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2 : ℝ) := by simp [D]
    _ ≤ (2 * b.short) * (2 * b.left) * (2 * b.right) := by gcongr
    _ = 8 * (b.short * b.left * b.right) := by ring
    _ ≤ 8 * (K * x X) := by gcongr
    _ = _ := by ring
  have hq : 1 / (8 * K) ≤ x X / (D : ℝ) := by
    apply (le_div_iff₀ hDp).mpr
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hDk)
  let W := (x X / (D : ℝ)) * (b.short / (d.1 : ℝ))
  have hW : 1 / (16 * K) ≤ W := calc
    _ = (1 / (8 * K)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hq ((le_div_iff₀ hD₀).mpr (by linarith)) (by positivity) (by positivity)
  have hsmall : 1 / (16 * K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hsmall' : 0 ≤ 1 / (16 * K) := by positivity
  have hSq' : (1 / (16 * K)) ^ 2 ≤ 1 / (16 * K) := by
    rw [pow_two]
    exact mul_le_of_le_one_right hsmall' hsmall
  have hsqrt : 1 / (16 * K) ≤ Real.sqrt W := by
    simpa only [Real.sqrt_sq hsmall'] using Real.sqrt_le_sqrt (hSq'.trans hW)
  simpa only [mul_comm (Real.sqrt W)] using (div_le_iff₀ (show 0 < 16 * K by positivity)).mp hsqrt

private theorem uncut_variation_bound (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (hX : 3 ≤ X) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ B * x X)
    (hleft : 1 ≤ b.left) (hright : 1 ≤ b.right) (hv : MeasurableSet b.vCut) (hw : MeasurableSet b.wCut) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℂ), IsFiniteMeasure μ ∧ Integrable g μ ∧
      RepresentsCenteredPrincipal X q { b with productCut := Set.univ } d μ g ∧
      (∫ y, ‖g y‖ ∂μ) ≤ (128 * B) * x X ^ (6 : ℕ) := by
  obtain ⟨μ, g, hf, hi, _, hrep, hvar⟩ := centeredPrincipal_measure_on X q
    { b with productCut := Set.univ } d (zero_lt_one.trans_le hleft) (zero_lt_one.trans_le hright)
    hv hw MeasurableSet.univ MeasurableSet.univ (Subset.rfl)
  refine ⟨μ, g, hf, hi, hrep, ?_⟩
  have hXp : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hL : L X ≤ 2 * x X := by
    unfold L
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * x X)]
  have hL' : 0 ≤ L X := zero_le_one.trans (smooth_height_le_log X hX)
  let S := maskedAtoms X d.1 (q / d.1) b.short b.nCut
  have hcard : (S.card : ℝ) ≤ 2 * x X := by
    have hs : S ⊆ Finset.Icc 1 (Y X) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hn : S.card ≤ Y X := (Finset.card_le_card hs).trans (by simp)
    simpa only [x, Y, Nat.cast_mul, Nat.cast_ofNat] using (show (S.card : ℝ) ≤ (Y X : ℝ) by exact_mod_cast hn)
  have hsum : (∑ n ∈ S, ‖b.c n‖) ≤ (2 * x X) * (B * x X) := calc
    _ ≤ ∑ _n ∈ S, B * x X := Finset.sum_le_sum fun n hn => hc n (Finset.mem_filter.mp hn).1
    _ = (S.card : ℝ) * (B * x X) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hV₁ := smoothSideVariation_le X d.2.1 (q / d.2.1) hX b.left hleft b.vCut hv b.leftLog
  have hV₂ := smoothSideVariation_le X d.2.2 (q / d.2.2) hX b.right hright b.wCut hw b.rightLog
  have hvar_nonneg (d v : ℕ) (A : ℝ) (cut : Set ℝ) (logWeight : Bool) :
      0 ≤ smoothSideVariation X d v A cut logWeight := by
    unfold smoothSideVariation
    exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
  have hV₁' := hvar_nonneg d.2.1 (q / d.2.1) b.left b.vCut b.leftLog
  have hV₂' := hvar_nonneg d.2.2 (q / d.2.2) b.right b.wCut b.rightLog
  calc
    _ ≤ (∑ n ∈ S, ‖b.c n‖) * smoothSideVariation X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog *
        smoothSideVariation X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog := hvar
    _ ≤ ((2 * x X) * (B * x X)) * (4 * x X * L X) * (4 * x X * L X) := by gcongr
    _ ≤ ((2 * x X) * (B * x X)) * (4 * x X * (2 * x X)) * (4 * x X * (2 * x X)) := by gcongr
    _ = _ := by ring

end DoubleSieve5LocalFourier

open DoubleSieve5LocalFourier in
set_option maxHeartbeats 1800000 in
/-- Mellin bound on the literal real sharp product interval, with both smooth densities
subtracted. The arithmetic input is the Stage 1 endpoint twist under Dirichlet GRH. -/
theorem ds5_principal_sharp_mellin (H : DirichletLZerosOnLine) (K κ : ℝ)
    (family : ℕ → Set TwoSmoothBox) (hK : 1 ≤ K) (hκ : 0 < κ) (hfamily : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ),
      32 ≤ X → b ∈ family X → FixedBox X b K → q ≤ Q X →
      (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
      (d.1 : ℝ) ≤ 2 * b.short → (d.2.1 : ℝ) ≤ 2 * b.left → (d.2.2 : ℝ) ≤ 2 * b.right →
      ∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) →
        ‖centeredPrincipal X q b d (fun y => DS5Plan.mellin (y / x X) t)‖ ≤
          C * Real.sqrt ((x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * (b.short / d.1)) * x X ^ κ := by
  let η := min (κ / 4) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hηκ : η ≤ κ / 4 := min_le_left _ _
  obtain ⟨A, hA, huncut⟩ := centeredPrincipal_uncut_bound H K η family hK hη hfamily
  obtain ⟨B, hB, hcoeff⟩ := hfamily η hη
  obtain ⟨L₀, hL₀, hL⟩ := height_subpower η hη
  obtain ⟨N, T, hN, hT, hcut⟩ := cutoff_mass_bounds η hη
  let C₁ := A * N + (128 * B * T) * (16 * K)
  let C₂ := (1280 * K * B * L₀ ^ 2) * (16 * K)
  refine ⟨C₁ + 2 * C₂, by dsimp [C₁, C₂]; positivity,
    fun X q _ b d hX hf hb hq hd hd₀ hd₁ hd₂ t ht => ?_⟩
  have hX₃ : 3 ≤ X := by omega
  have hx : 32 ≤ x X := by unfold x; exact_mod_cast hX
  have hx₁ : 1 ≤ x X := by linarith
  have hXp : 0 < x X := by linarith
  have hxκ : 1 ≤ x X ^ κ := Real.one_le_rpow hx₁ hκ.le
  have hb' := hb
  obtain ⟨_, hleft, hright, _, hsc, _, ⟨lv, rv, hv⟩, ⟨lw, rw', hw⟩, l, r, hl, hr, hp⟩ := hb'
  have hv' : MeasurableSet b.vCut := hv ▸ measurableSet_Ioc
  have hw' : MeasurableSet b.wCut := hw ▸ measurableSet_Ioc
  let D := d.1 * d.2.1 * d.2.2
  let W := (x X / (D : ℝ)) * (b.short / d.1)
  have hDp : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd.1 (NeZero.pos q))
      (Nat.pos_of_dvd_of_pos hd.2.1 (NeZero.pos q))) (Nat.pos_of_dvd_of_pos hd.2.2 (NeZero.pos q))
  have hW : 1 ≤ (16 * K) * Real.sqrt W := sqrt_principal_scale_lower X b d K hK hXp hDp hsc hd₀ hd₁ hd₂
  have hDpR : 1 ≤ (D : ℝ) := by exact_mod_cast hDp
  by_cases hlr : l ≤ r
  swap
  · have hpe : b.productCut = Ioc (α := ℝ) 0 0 := by rw [hp, Set.Ioc_eq_empty (by linarith), Set.Ioc_self]
    rw [cutoff_test_comparison X q b d hpe t, norm_zero]
    positivity
  let ψ := productLogCutoff (x X) l r hXp
  let p (y : ℝ) := Real.log (y / x X)
  have hpm : Measurable p := Real.measurable_log.comp (measurable_id.div_const _)
  let τ := t / (2 * Real.pi)
  let E (u z : ℝ) := e (u * z)
  have hEm (u : ℝ) : Measurable (E u) := contDiff_e.continuous.measurable.comp (measurable_id.const_mul _)
  have hEb (u z : ℝ) : ‖E u z‖ ≤ 1 := (norm_e _).le
  have hψ (z : ℝ) : ‖ψ z‖ ≤ 1 := logIntervalCutoff_norm_le _ _ _ _ _
  obtain ⟨hNL, hTail⟩ := hcut X l r hXp hX hl hr hlr
  have hcn (n : ℕ) (hn : n ∈ dyad X b.short) : ‖b.c n‖ ≤ B * x X := calc
    _ ≤ B * x X ^ η := (hcoeff X b hX₃ hf).1 n hn
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hη₁) hB.le
  obtain ⟨μ, g, hμ, hg, hrep, hvar⟩ :=
    uncut_variation_bound X q b d hX₃ hB.le hcn hleft hright hv' hw'
  let : IsFiniteMeasure μ := hμ
  obtain ⟨G, hG, _, hGvar, hGrep⟩ := push_finite_density hg hpm MeasurableSet.univ (by simp)
  let ν := μ.map p
  have hLog (F : ℝ → ℂ) (hFm : Measurable F) (hF : ∀ z, ‖F z‖ ≤ 1) :
      centeredPrincipal X q { b with productCut := Set.univ } d (F ∘ p) =
        ∫ z, G z * F z ∂ν := by
    exact (hrep (F ∘ p) (hFm.comp hpm) (fun y => hF (p y))).trans (hGrep F hFm hF).symm
  have hπ : 0 < 2 * Real.pi := by positivity
  have hFreq (u : ℝ) (hu : |u| ≤ x X ^ (4 : ℕ) / (2 * Real.pi)) :
      ‖∫ z, G z * E u z ∂ν‖ ≤ A * Real.sqrt W * x X ^ η := by
    have hut : |2 * Real.pi * u| ≤ x X ^ (4 : ℕ) := by
      rw [abs_mul, abs_of_pos hπ, mul_comm]
      exact (le_div_iff₀ hπ).mp hu
    rw [← hLog (E u) (hEm u) (hEb u)]
    have hcomp : E u ∘ p = fun y => DS5Plan.mellin (y / x X) (2 * Real.pi * u) := by
      funext y
      simp only [Function.comp_apply, E, p, DS5Plan.mellin]
      congr 1
      field_simp
    rw [hcomp]
    exact huncut X q b d hX₃ hf hb hq hd hd₁ hd₂ _ hut
  have hFreq' : |τ| + x X ^ (2 : ℕ) ≤ x X ^ (4 : ℕ) / (2 * Real.pi) := by
    dsimp only [τ]
    rw [abs_div, abs_of_pos hπ]
    apply (le_div_iff₀ hπ).mpr
    have hz : (1 + 2 * Real.pi) ≤ x X ^ (2 : ℕ) := by
      nlinarith [Real.pi_lt_four, sq_nonneg (x X - 32)]
    calc
      _ = |t| + x X ^ (2 : ℕ) * (2 * Real.pi) := by field_simp
      _ ≤ x X ^ (2 : ℕ) + x X ^ (2 : ℕ) * (2 * Real.pi) := add_le_add ht le_rfl
      _ = x X ^ (2 : ℕ) * (1 + 2 * Real.pi) := by ring
      _ ≤ x X ^ (2 : ℕ) * x X ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  let f₁ (y : ℝ) := (Ioc l r).indicator (E τ ∘ p) y
  let f₂ (y : ℝ) := E τ (p y) * ψ (p y)
  have hf₁m : Measurable f₁ := ((hEm τ).comp hpm).indicator measurableSet_Ioc
  have hf₂m : Measurable f₂ := ((hEm τ).comp hpm).mul (ψ.continuous.measurable.comp hpm)
  have hf₁ (y : ℝ) : ‖f₁ y‖ ≤ 1 := by
    by_cases hy : y ∈ Ioc l r <;> simp [f₁, hy, E, norm_e]
  have hf₂ (y : ℝ) : ‖f₂ y‖ ≤ 1 := by
    simpa only [f₂, norm_mul, E, norm_e, one_mul] using hψ (p y)
  let f₀ (y : ℝ) := if 0 < y then (f₁ y - f₂ y) / 2 else 0
  have hf₀m : Measurable f₀ :=
    ((hf₁m.sub hf₂m).div_const _).piecewise measurableSet_Ioi measurable_const
  have htest (y : ℝ) : ‖(f₁ y - f₂ y) / (2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num)).mpr ((norm_sub_le _ _).trans (by linarith [hf₁ y, hf₂ y]))
  have hf₀ (y : ℝ) : ‖f₀ y‖ ≤ 1 := by
    by_cases hy : 0 < y
    · simpa only [f₀, if_pos hy] using htest y
    · simp [f₀, hy]
  have hequal (y : ℝ) (hy : 0 < y)
      (h : ψ (p y) = if y ∈ Ioc l r then 1 else 0) : f₀ y = 0 := by
    simp only [f₀, if_pos hy, f₁, f₂, h]
    by_cases hy' : y ∈ Ioc l r <;> simp [hy']
  have hFN (n : ℕ) (hn : 0 < n) : f₀ n = 0 :=
    hequal n (by exact_mod_cast hn) (productLogCutoff_at_nat hx hXp hl hr hlr hn)
  have hFzero (y : ℝ) (hy : y ∉ Icc (l - 1) (l + 1) ∪ Icc (r - 1) (r + 1)) : f₀ y = 0 := by
    by_cases hy₀ : 0 < y
    · exact hequal y hy₀ (productLogCutoff_off_strips hx hXp hl hr hlr hy₀
        (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h)))
    · exact if_neg hy₀
  have hsharp : centeredPrincipal X q b d (fun y => DS5Plan.mellin (y / x X) t) =
      centeredPrincipal X q { b with productCut := Set.univ } d f₁ := by
    have htest' (y : ℝ) : E τ (p y) = DS5Plan.mellin (y / x X) t := by
      unfold E τ p DS5Plan.mellin
      rw [div_mul_eq_mul_div]
    simp only [centeredPrincipal, hp, Set.mem_univ, if_true, f₁, indicator, Function.comp_apply, htest']
  have hEq : (centeredPrincipal X q { b with productCut := Set.univ } d f₁) -
      (centeredPrincipal X q { b with productCut := Set.univ } d f₂) =
      2 * centeredPrincipal X q { b with productCut := Set.univ } d f₀ := by
    have hfg : centeredPrincipal X q { b with productCut := Set.univ } d f₀ =
        centeredPrincipal X q { b with productCut := Set.univ } d (fun y => (f₁ y - f₂ y) / 2) :=
      uncut_congr_pos X q b d (zero_lt_one.trans_le hleft) (zero_lt_one.trans_le hright) hv' hw'
        (fun y hy => if_pos hy)
    rw [hfg, hrep f₁ hf₁m hf₁, hrep f₂ hf₂m hf₂,
      hrep (fun y => (f₁ y - f₂ y) / 2) ((hf₁m.sub hf₂m).div_const _) htest, ← integral_const_mul]
    have hi₁ := hg.mul_bdd hf₁m.aestronglyMeasurable (.of_forall hf₁)
    have hi₂ := hg.mul_bdd hf₂m.aestronglyMeasurable (.of_forall hf₂)
    rw [← integral_sub hi₁ hi₂]
    exact integral_congr_ae (.of_forall fun y => by
      change g y * f₁ y - g y * f₂ y = (2 : ℂ) * (g y * ((f₁ y - f₂ y) / 2))
      ring)
  have hSmall : ‖centeredPrincipal X q { b with productCut := Set.univ } d f₂‖ ≤
      C₁ * Real.sqrt W * x X ^ κ := by
    have hlog := hLog (fun z => E τ z * ψ z) ((hEm τ).mul ψ.continuous.measurable)
      (fun z => by rw [norm_mul, show ‖E τ z‖ = 1 from norm_e _, one_mul]; exact hψ z)
    change ‖centeredPrincipal X q { b with productCut := Set.univ } d
      ((fun z => E τ z * ψ z) ∘ p)‖ ≤ _
    rw [hlog]
    simp only [← mul_assoc]
    have hConv := cutoff_mellin_le hG ψ hFreq' hFreq
    refine hConv.trans ?_
    have hLow := (setIntegral_le_integral (𝓕 ψ).integrable.norm
      (.of_forall fun u => norm_nonneg (𝓕 ψ u)) (s := Icc (-(x X ^ (2 : ℕ))) (x X ^ (2 : ℕ)))).trans hNL
    have hV := hGvar.trans hvar
    have hPow : x X ^ η * x X ^ η ≤ x X ^ κ := by
      rw [← Real.rpow_add hXp]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    calc
      _ ≤ (A * Real.sqrt W * x X ^ η) * (N * x X ^ η) +
          ((128 * B) * x X ^ (6 : ℕ)) * (T / x X ^ (6 : ℕ)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hLow (by positivity))
        exact mul_le_mul hV hTail (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      _ = (A * N) * Real.sqrt W * (x X ^ η * x X ^ η) + 128 * B * T := by field_simp
      _ ≤ (A * N) * Real.sqrt W * x X ^ κ + (128 * B * T) * ((16 * K) * Real.sqrt W * x X ^ κ) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hPow (by positivity))
        exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hW hxκ)
      _ = _ := by dsimp [C₁]; ring
  have hErr : ‖centeredPrincipal X q { b with productCut := Set.univ } d f₀‖ ≤
      C₂ * Real.sqrt W * x X ^ κ := by
    have herr := centeredPrincipal_boundary_le X hX₃ q b d hd hb
      (B := B * x X ^ η) (by positivity) (hcoeff X b hX₃ hf).1 l r
      (by linarith) (by linarith) f₀ hf₀m hf₀ hFN hFzero
    have hPow : x X ^ η * (x X ^ η) ^ 2 ≤ x X ^ κ := by
      simp only [pow_two, ← Real.rpow_add hXp]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    calc
      _ ≤ 1280 * K * (B * x X ^ η) * L X ^ 2 / (D : ℝ) := herr
      _ ≤ 1280 * K * (B * x X ^ η) * L X ^ 2 := div_le_self (by positivity) hDpR
      _ ≤ 1280 * K * (B * x X ^ η) * (L₀ * x X ^ η) ^ 2 := by
        have hPos := zero_le_one.trans (smooth_height_le_log X hX₃)
        have hL' := hL X hX₃
        gcongr
      _ = (1280 * K * B * L₀ ^ 2) * (x X ^ η * (x X ^ η) ^ 2) := by ring
      _ ≤ (1280 * K * B * L₀ ^ 2) * x X ^ κ := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (1280 * K * B * L₀ ^ 2) * ((16 * K) * Real.sqrt W) * x X ^ κ :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hW) (by positivity)
          _ = _ := by dsimp [C₂]; ring
  rw [hsharp, ← sub_add_cancel (centeredPrincipal X q { b with productCut := Set.univ } d f₁)
    (centeredPrincipal X q { b with productCut := Set.univ } d f₂), hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left hErr (by norm_num)) hSmall).trans_eq (by ring)

/-- Both frozen principal estimates on the widened Farey chart. -/
theorem ds5_principal_estimates : DS5Plan.principalEstimates := by
  intro H K ε family hK hε hfamily
  let κ := ε / 8
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨CM, hCM, hM⟩ := ds5_principal_sharp_mellin H K κ family hK hκ hfamily
  obtain ⟨CE, hCE, XE, hXE, hEnergy⟩ := ds5_principal_centered_box K ε family hK hε hfamily
  obtain ⟨CC, hCC, XC, hXC, hContinuous⟩ := ds5_principal_continuous_box K ε family hK hε hfamily
  obtain ⟨XM, hXM⟩ := exists_nat_gt (CM ^ κ⁻¹)
  let X₀ := max 32 (max (max XE XC) XM)
  refine ⟨CE + CC, by positivity, X₀, (by decide : (3 : ℕ) ≤ 32).trans (le_max_left _ _),
    fun X hXX₀ b q _ d hf hb hq hd hd₀ hd₁ hd₂ => ?_⟩
  have hX₃₂ : 32 ≤ X := (le_max_left _ _).trans hXX₀
  have hXE' : XE ≤ X := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hXX₀
  have hXC' : XC ≤ X := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hXX₀
  have hXM' : XM ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXX₀
  have hXp : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hC : CM ≤ x X ^ κ := calc
    _ = (CM ^ κ⁻¹) ^ κ := by rw [← Real.rpow_mul hCM.le, inv_mul_cancel₀ hκ.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (hXM.le.trans (by unfold x; exact_mod_cast hXM')) hκ.le
  let W := (x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * (b.short / d.1)
  have hM' (t : ℝ) (ht : |t| ≤ x X ^ (2 : ℕ)) :
      ‖DoubleSieve5LocalFourier.centeredPrincipal X q b d (fun y => DS5Plan.mellin (y / x X) t)‖ ≤
        Real.sqrt W * x X ^ (ε / 4) := calc
    _ ≤ CM * Real.sqrt W * x X ^ κ := hM X q b d hX₃₂ hf hb hq hd hd₀ hd₁ hd₂ t ht
    _ ≤ x X ^ κ * Real.sqrt W * x X ^ κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) (by positivity)
    _ = Real.sqrt W * x X ^ (ε / 4) := by
      rw [mul_comm (x X ^ κ) (Real.sqrt W), mul_assoc, ← Real.rpow_add hXp,
        show κ + κ = ε / 4 by dsimp [κ]; ring]
  have hEnergy' := hEnergy X hXE' b q d hf hb hd hd₀ hd₁ hd₂ hM'
  have hCont' := hContinuous X hXC' b q d hf hb hq hd
  have hn : 0 ≤ b.short := zero_le_one.trans hb.1
  have hΔ : 0 ≤ deltaQ X q := by unfold deltaQ; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  constructor
  · refine hEnergy'.trans ?_
    have hmul : CE * (q : ℝ) * deltaQ X q * W ≤ (CE + CC) * (q : ℝ) * deltaQ X q * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCC.le) (Nat.cast_nonneg q)) hΔ) hW
    have hφ := sq_nonneg (Nat.totient (q / q.gcd (d.1 * d.2.1 * d.2.2)) : ℝ)
    simpa only [W, ← mul_assoc] using
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hφ) (Real.rpow_nonneg hXp.le ε)
  · intro β _
    exact (hCont' β).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCE.le) (by positivity)) (by positivity))

end

end Goldbach
