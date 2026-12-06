import Goldbach.DoubleSieve6MeanAbel
import Goldbach.DoubleSieve6Compare
import Batteries.Tactic.OpenPrivate

/-! The signed model formula for a single summand, in either slot order. -/

namespace Goldbach.DS6

open Finset
open scoped Classical

noncomputable section

open private addCount_as_sum addCount_swap addCount_model_right from Goldbach.PowerSavingGap
open private weighted_density_sum one_le_cutoff weight_budget from Goldbach.SieveRangeGap

def rampedWeight (s : Slot) (W : DSWeight) : DSWeight :=
  fun X j => W X j * commonCutoff s X j

def Branch.modelValue (b : Branch) (p : SRParams) (X N : ℕ) : ℝ :=
  b.correlation (fun j => ((b.profile X j * modelR (srR₀ X p) j : ℝ) : ℂ)) X N

theorem branch_modelValue_eq_sub (b : Branch) (p : SRParams) (X N : ℕ) :
    b.modelValue p X N =
      b.correlation (dsWC b.whole X) X N - b.correlation (b.center p X) X N := by
  cases hs : b.slot
  all_goals
    simp only [Branch.modelValue, Branch.correlation, hs, addCount, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj, hjN, hjTop⟩ := mem_filter.mp hj
  · have h : N - j ∈ Icc 1 (Y X) := mem_Icc.mpr ⟨by omega, hjTop⟩
    simp only [Branch.center, h, if_true, dsWC, Complex.ofReal_sub, ← mul_sub, ← Complex.sub_re]
    ring_nf
  · simp only [Branch.center, hj, if_true, dsWC, Complex.ofReal_sub, ← sub_mul, ← Complex.sub_re]
    ring_nf

private theorem sum_to_convolution {A : Type*} [AddCommMonoid A] {X N : ℕ}
    (hN : N ≤ Y X) (F : ℕ → A) (hz : ∀ j, N ≤ j → F j = 0) :
    ∑ j ∈ Ioc 0 (Y X), F j = ∑ j ∈ Ioc 0 (N - 1), F j := by
  symm
  refine sum_subset (Ioc_subset_Ioc_right (by omega)) ?_
  intro j hj hout
  simp only [mem_Ioc] at hj hout
  exact hz j (by omega)

private theorem test_sum_matches_overlap (s : Slot) {X N : ℕ} (hX : 0 < X) (hN : N ≤ Y X) :
    ∑ j ∈ Ioc 0 (Y X), rampedTest s (commonCutoff s.other) X N j = cutoffOverlap X N := by
  let wc (s : Slot) (j : ℕ) : ℂ := (commonCutoff s X j : ℂ)
  have hadd (s : Slot) : (addCount (wc s) (wc s.other) (Y X) N).re =
      ∑ j ∈ Ioc 0 (Y X), rampedTest s (commonCutoff s.other) X N j := by
    rw [addCount_as_sum hN, Complex.re_sum, sum_to_convolution hN _ (fun j hj => by
      simp [rampedTest, DS5Plan.reflectedProfile, not_lt_of_ge hj])]
    refine sum_congr rfl fun j hj => ?_
    have hjN : j < N := by obtain ⟨_, _⟩ := mem_Ioc.mp hj; omega
    simp only [rampedTest, DS5Plan.reflectedProfile, hjN, if_true, wc, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hswap : (addCount (wc s) (wc s.other) (Y X) N).re =
      (addCount (wc .left) (wc .right) (Y X) N).re := by
    cases s
    · rfl
    · exact congrArg Complex.re (addCount_swap hN (wc .right) (wc .left))
  rw [← hadd s, hswap]
  change (addCount (wc .left) (wc (.left : Slot).other) (Y X) N).re = cutoffOverlap X N
  rw [hadd .left, cutoffOverlap]
  have hset : Ioc 0 (Y X) = Icc 1 (Y X) := by ext j; simp only [mem_Ioc, mem_Icc]; omega
  rw [hset]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j < N
  · simp [rampedTest, DS5Plan.reflectedProfile, hj, Slot.other]
  · have h0 : commonCutoff .right X 0 = 0 := by
      by_contra h
      exact (Nat.not_lt_zero _) (cutoff_window_support .right hX h).1
    simp [rampedTest, DS5Plan.reflectedProfile, hj, show N - j = 0 by omega, h0]

private theorem modelValue_as_addCount (b : Branch) (p : SRParams) {W : DSWeight}
    {X N : ℕ} (hN : N ≤ Y X)
    (hW : ∀ j, b.decomposed X j = rampedWeight b.slot W X j) :
    b.modelValue p X N =
      (addCount (fun j => dsWC W X j * (rampedTest b.slot b.profile X N j : ℂ))
        (model (srR₀ X p)) (Y X) N).re := by
  let V (j : ℕ) : ℂ := ((b.profile X j * modelR (srR₀ X p) j : ℝ) : ℂ)
  have hComm : b.modelValue p X N = (addCount (dsWC b.decomposed X) V (Y X) N).re := by
    cases hs : b.slot
    · simp only [Branch.modelValue, Branch.correlation, hs, V]
    · simp only [Branch.modelValue, Branch.correlation, hs, V]
      rw [addCount_swap hN]
  rw [hComm, addCount_as_sum hN, addCount_as_sum hN]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjN : j < N := by obtain ⟨_, _⟩ := mem_Ioc.mp hj; omega
  simp only [V, dsWC, hW, rampedWeight, rampedTest, DS5Plan.reflectedProfile, hjN, if_true,
    model, Complex.ofReal_mul]
  ring

/-- This fixed record is used only for the modulus cutoff and its weight
budget. Both have the same cutoff exponent at every DS6 branch record. -/
private def modelParams : DS5Plan.Params where
  a := 3 / 20
  gap := by norm_num [DS5Plan.theta]
  a_lt := by norm_num
  r := 1 / 1000
  r_pos := by norm_num
  r_le := by norm_num
  stop_slack := by norm_num [DS5Plan.theta]

private theorem modelParams_nu : srNu modelParams.primeSide = 1 / 30 := by
  norm_num [srNu, modelParams, DS5Plan.Params.primeSide]

private theorem modelParams_eps : srEps modelParams.primeSide ≤ 1 / 100 := by
  norm_num [srEps, srLambda, srR, modelParams, DS5Plan.Params.primeSide]

private theorem relative_model_error (H : DirichletLZerosOnLine) (b : Branch) (p : SRParams)
    (hp : srNu p = 1 / 30) {W : DSWeight} {t : ℝ} (ht : 1 / 8 < t)
    (hW : ∀ X j, b.decomposed X j = rampedWeight b.slot W X j)
    (hClass : DS5Plan.classEstimate W t) (hProfile : DS5Plan.ProfileRegular b.profile)
    (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ N, 1 ≤ N → N ≤ Y X →
      |b.modelValue p X N - singularTrunc (srR₀ X p) N *
        (∑ j ∈ Ioc 0 (Y X), W X j * rampedTest b.slot b.profile X N j)| ≤ η * x X := by
  obtain ⟨C, hC, Xc, hXc, hc⟩ := ramped_signed_class b.slot hClass hProfile H modelParams
    (1 / 200) (by norm_num)
  obtain ⟨Xw, _, hw⟩ := weight_budget modelParams.primeSide
  obtain ⟨Xe, _, he⟩ := ps_log_budget_of (C / η) (1 / 100) 0 (by norm_num)
  refine ⟨max Xc (max Xw Xe), hXc.trans (le_max_left ..), ?_⟩
  intro X hX N hN₀ hN
  have hxc : Xc ≤ X := (le_max_left ..).trans hX
  have hxw : Xw ≤ X := (le_max_left ..).trans ((le_max_right ..).trans hX)
  have hxe : Xe ≤ X := (le_max_right ..).trans ((le_max_right ..).trans hX)
  have hX₁ : 1 ≤ X := by omega
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr hX₁
  have hx : 0 < x X := zero_lt_one.trans_le hx₁
  have hR : srR₀ X p = srR₀ X modelParams.primeSide := by rw [srR₀, srR₀, hp, modelParams_nu]
  let R := srR₀ X p
  let a (j : ℕ) := dsWC W X j * (rampedTest b.slot b.profile X N j : ℂ)
  let S := ∑ j ∈ Ioc 0 (Y X), a j
  have hS : S = ((∑ j ∈ Ioc 0 (Y X), W X j * rampedTest b.slot b.profile X N j : ℝ) : ℂ) := by
    simp [S, a, dsWC]
  have hClassEq (d : ℕ) :
      classSum a 0 (N - 1) d N = ∑ j ∈ Ioc 0 (Y X),
        (if j ≡ N [MOD d] then dsWC W X j else 0) * (rampedTest b.slot b.profile X N j : ℂ) := by
    unfold classSum
    rw [sum_filter]
    rw [sum_to_convolution hN _ (fun j hj => by
      simp [rampedTest, DS5Plan.reflectedProfile, not_lt_of_ge hj])]
    exact sum_congr rfl fun j _ => by by_cases hj : j ≡ N [MOD d] <;> simp [a, hj]
  have hR₁ : 1 ≤ R := one_le_cutoff hX₁ p
  have hErr : ‖addCount a (model R) (Y X) N - (singularTrunc R N : ℂ) * S‖ ≤
      weightTotal R * (C * x X ^ (1 - t / 2 + 1 / 200)) := by
    rw [addCount_model_right hN, ← weighted_density_sum hR₁ hN₀, sum_mul, ← sum_sub_distrib,
      weightTotal, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hClassEq]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hc X hxc N d hN (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans_eq hR)
  have hPower : (srNu modelParams.primeSide + srEps modelParams.primeSide) +
      (1 - t / 2 + 1 / 200) ≤ 1 - (1 / 100 : ℝ) := by
    rw [modelParams_nu]
    linarith [modelParams_eps]
  have hWbound : weightTotal R ≤ x X ^ (srNu modelParams.primeSide + srEps modelParams.primeSide) :=
    by simpa only [R, hR] using hw X hxw
  rw [modelValue_as_addCount b p hN (hW X)]
  calc
    _ ≤ ‖addCount a (model R) (Y X) N - (singularTrunc R N : ℂ) * S‖ := by
      simpa only [Complex.sub_re, hS, ← Complex.ofReal_mul, Complex.ofReal_re] using
        Complex.abs_re_le_norm (addCount a (model R) (Y X) N - (singularTrunc R N : ℂ) * S)
    _ ≤ _ := hErr
    _ ≤ x X ^ (srNu modelParams.primeSide + srEps modelParams.primeSide) *
          (C * x X ^ (1 - t / 2 + 1 / 200)) :=
      mul_le_mul_of_nonneg_right hWbound (by positivity)
    _ ≤ C * x X ^ (1 - (1 / 100 : ℝ)) := by
      rw [mul_comm C, ← mul_assoc, ← Real.rpow_add hx, mul_comm _ C]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hPower) hC.le
    _ ≤ η * x X := by
      have hbud := he X hxe
      rw [pow_zero, mul_one, abs_of_pos (div_pos hC hη)] at hbud
      have hb := (div_le_iff₀ hη).mp hbud
      rw [Real.rpow_sub hx, Real.rpow_one]
      calc C * (x X / x X ^ (1 / 100 : ℝ)) = (C / x X ^ (1 / 100 : ℝ)) * x X := by ring
        _ ≤ η * x X := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr (by linarith)) hx.le

/-- The signed main term has the same overlap in both orientations. The
subinterval-mean error stays inside the singular-series factor. -/
theorem ramped_model_product (H : DirichletLZerosOnLine) (b : Branch) (p : SRParams)
    (hp : srNu p = 1 / 30) {W : DSWeight} {t d v : ℝ} (ht : 1 / 8 < t)
    (hW : ∀ X j, b.decomposed X j = rampedWeight b.slot W X j)
    (hMean : DS5Plan.SubintervalMean W b.slot.support d)
    (hClass : DS5Plan.classEstimate W t)
    (hReg : DS5Plan.ProfileRegular b.profile)
    (hProfile : DS5Plan.UniformProfile b.profile (commonCutoff b.slot.other) v)
    (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ N ∈ dsTargetSet X,
      |b.modelValue p X N - singularTrunc (srR₀ X p) N * (d * v * cutoffOverlap X N)| ≤
        singularTrunc (srR₀ X p) N * (η * x X) + η * x X := by
  obtain ⟨Xc, hXc, hc⟩ := relative_model_error H b p hp ht hW hClass hReg η hη
  obtain ⟨Xm, hXm, hm⟩ := ramped_signed_mean b.slot hMean hReg (η / 2) (by positivity)
  let δ := η / (4 * (|d| + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Xv, hXv, hv⟩ := hProfile δ hδ
  have htPow : 0 < srNu p := by rw [hp]; norm_num
  obtain ⟨Xr, hXr, hr⟩ := ps_log_budget_of 2 (srNu p) 0 htPow
  refine ⟨max (max Xc Xm) (max Xv Xr), by omega, ?_⟩
  intro X hX N hN
  simp only [max_le_iff] at hX
  obtain ⟨⟨hxc, hxm⟩, hxv, hxr⟩ := hX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨hNX, hNY⟩, hEven, -, hNlo, _⟩ := DoubleSieve3Gap.target_mem hN
  have hNY' : N ≤ Y X := hNY
  let T := Ioc 0 (Y X)
  let F (j : ℕ) := rampedTest b.slot b.profile X N j
  let G (j : ℕ) := rampedTest b.slot (commonCutoff b.slot.other) X N j
  have hDiff (j : ℕ) : |F j - v * G j| ≤ δ := by
    by_cases hj : j < N
    · have hNj : N - j ∈ Icc 1 (Y X) := mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [F, G, rampedTest, DS5Plan.reflectedProfile, hj, if_true]
      rw [mul_left_comm v, ← mul_sub, abs_mul, abs_of_nonneg (cutoff_nonneg b.slot X j)]
      exact (mul_le_mul_of_nonneg_left (hv X hxv _ hNj) (cutoff_nonneg b.slot X j)).trans
        (mul_le_of_le_one_left hδ.le (cutoff_le_one b.slot X j))
    · simp [F, G, rampedTest, DS5Plan.reflectedProfile, hj, hδ.le]
  have hApprox : |(∑ j ∈ T, F j) - v * ∑ j ∈ T, G j| ≤ 2 * x X * δ := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hDiff j).trans_eq ?_)
    simp [T, Y, x, Nat.card_Ioc, nsmul_eq_mul]
  have hCoeff : |d * ((∑ j ∈ T, F j) - v * ∑ j ∈ T, G j)| ≤ (η / 2) * x X := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hApprox (abs_nonneg _)).trans ?_
    have hδ' : 4 * (|d| + 1) * δ = η := by dsimp [δ]; field_simp
    nlinarith only [hδ', mul_nonneg hx.le hδ.le, congrArg (fun y : ℝ => y * x X) hδ']
  have hMain : |(∑ j ∈ T, W X j * F j) - d * v * cutoffOverlap X N| ≤ η * x X := by
    have hO : ∑ j ∈ T, G j = cutoffOverlap X N := test_sum_matches_overlap b.slot (by omega) hNY'
    rw [← hO]
    let A := ∑ j ∈ T, W X j * F j
    let B := d * ∑ j ∈ T, F j
    let C := d * v * ∑ j ∈ T, G j
    change |A - C| ≤ _
    have hAB : |A - B| ≤ η / 2 * x X := hm X hxm N hNY'
    have hBC : |B - C| ≤ η / 2 * x X := by
      have h : B - C = d * ((∑ j ∈ T, F j) - v * ∑ j ∈ T, G j) := by dsimp [B, C]; ring
      rw [h]
      exact hCoeff
    exact ((abs_sub_le A B C).trans (add_le_add hAB hBC)).trans_eq (by ring)
  let R := srR₀ X p
  let S := singularTrunc R N
  have hR : 2 ≤ R := Nat.le_floor (by simpa [R, srR₀] using hr X hxr)
  have hS : 1 ≤ S := singularTrunc_ge_one hR hEven (by omega)
  let C := d * v * cutoffOverlap X N
  let Q := ∑ j ∈ T, W X j * F j
  have hC : |b.modelValue p X N - S * Q| ≤ η * x X := hc X hxc N (by omega) hNY'
  calc
    _ ≤ |b.modelValue p X N - S * Q| + |S * Q - S * C| := abs_sub_le _ _ _
    _ ≤ η * x X + S * (η * x X) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans hS)]
      exact add_le_add hC (mul_le_mul_of_nonneg_left hMain (zero_le_one.trans hS))
    _ = _ := add_comm _ _

end

end Goldbach.DS6
