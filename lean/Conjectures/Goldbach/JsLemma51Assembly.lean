import Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmPrimitiveEulerLoss
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmSmoothingKernelMellin
import Conjectures.Goldbach.RhSchoenfeldPsi
import Mathlib

/- Full stated modulus range of JS Lemma 5.1. The Abel identity adapts
Mathlib's Chebyshev proof. The finite character-orthogonality calculation
adapts the Goldbach project's Cut3cf101eed185c8da5bc478ec (Apache 2.0).
The smoothed formula and Trudgian zero count are credited via their
verified community modules. The linear large-modulus estimate adapts the elementary bounds of verified Task2cd45dcb6a324c35c44bc6fc. -/

namespace GoldbachResidueAbel
open Finset Real MeasureTheory


noncomputable def count (d a : ℕ) (x : ℝ) : ℝ :=
  (((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ)

private noncomputable def weight (d a n : ℕ) : ℝ :=
  if n.Prime ∧ Nat.ModEq d n a then log n else 0

noncomputable def theta (d a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, weight d a n

theorem theta_eq_sum (d a : ℕ) (x : ℝ) :
    theta d a x = ∑ p ∈ (range (⌊x⌋₊ + 1)).filter
      (fun n => n.Prime ∧ Nat.ModEq d n a), log (p : ℝ) := by
  simp [theta, weight, sum_filter, Nat.range_succ_eq_Icc_zero]

theorem count_eq_theta_div_log_add_integral (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    count d a x = theta d a x / log x + ∫ t in 2..x, theta d a t / (t * log t ^ 2) := by
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (log (n : ℝ))⁻¹ * weight d a n
  · simp only [count, card_eq_sum_ones, Nat.range_succ_eq_Icc_zero, sum_filter]
    push_cast
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime ∧ Nat.ModEq d n a
    · have hp : log (n : ℝ) ≠ 0 := log_ne_zero_of_pos_of_ne_one
          (by exact_mod_cast hn.1.pos) (by exact_mod_cast hn.1.ne_one)
      simp [weight, hn, hp]
    · simp [weight, hn]
  rw [sum_mul_eq_sub_integral_mul₁ (weight d a) (f := fun t : ℝ => (log t)⁻¹)
    (by simp [weight]) (by simp [weight]), ← intervalIntegral.integral_of_le hx]
  · change (log x)⁻¹ * theta d a x - _ = _
    have h : (∫ t in 2..x, deriv (fun z : ℝ => (log z)⁻¹) t * theta d a t) =
        -(∫ t in 2..x, theta d a t / (t * log t ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => by simp [field]
    change (log x)⁻¹ * theta d a x -
      (∫ t in 2..x, deriv (fun z : ℝ => (log z)⁻¹) t * theta d a t) = _
    rw [h]
    ring
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_
      (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt <| by fun_prop (disch := positivity)

private theorem theta_integrable (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => theta d a t / (t * log t ^ 2)) volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  simp only [theta, div_eq_inv_mul]
  apply integrableOn_mul_sum_Icc _ (by norm_num)
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
  exact ContinuousAt.continuousWithinAt <| by fun_prop (disch := positivity)

theorem count_sub_integral_eq (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    count d a x - (∫ t in (2 : ℝ)..x, 1 / log t) / d.totient =
      (theta d a x - x / d.totient) / log x +
      (∫ t in (2 : ℝ)..x, (theta d a t - t / d.totient) / (t * log t ^ 2)) +
      (2 / log 2) / d.totient := by
  have htpos (t : ℝ) (ht : t ∈ Set.uIcc 2 x) : 1 < t := by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  have hi : IntervalIntegrable (fun t : ℝ => 1 / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 : t ≠ 0 := by linarith [htpos t ht]
    have hl := (log_pos (htpos t ht)).ne'
    exact (continuousAt_const.div (continuousAt_log ht0) hl).continuousWithinAt
  have hj := Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num : (1:ℝ)<2)
    (show 1 < x by linarith)
  have main := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (2 : ℝ)) (b := x) (f := fun t : ℝ => t / log t)
    (f' := fun t => 1 / log t - 1 / log t ^ 2) (fun t ht => by
      have ht0 : t ≠ 0 := by linarith [htpos t ht]
      have hl := (log_pos (htpos t ht)).ne'
      have eq : 1 / log t - 1 / log t ^ 2 =
          (1 * log t - id t * t⁻¹) / log t ^ 2 := by
        simp only [id_eq]
        field_simp
      rw [eq]
      exact (hasDerivAt_id t).div (hasDerivAt_log ht0) hl) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at main
  have split : (∫ t in (2 : ℝ)..x, (theta d a t - t / d.totient) / (t * log t ^ 2)) =
      (∫ t in (2 : ℝ)..x, theta d a t / (t * log t ^ 2)) -
      (∫ t in (2 : ℝ)..x, 1 / log t ^ 2) / d.totient := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (theta_integrable d a hx)
      (hj.div_const _)]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : t ≠ 0 := by linarith [htpos t ht]
    dsimp only
    rw [sub_div]
    simp [field]
  rw [count_eq_theta_div_log_add_integral d a hx, split]
  linear_combination -(↑d.totient : ℝ)⁻¹ * main


noncomputable def countError (d a : ℕ) (x : ℝ) : ℝ :=
  count d a x - (∫ t in (2 : ℝ)..x, 1 / log t) / d.totient

noncomputable def thetaError (d a : ℕ) (x : ℝ) : ℝ :=
  theta d a x - x / d.totient

private theorem kernel_integrable (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => thetaError d a t / (t * log t ^ 2)) volume 2 x := by
  have hj := Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num : (1:ℝ)<2)
    (show 1 < x by linarith)
  apply ((theta_integrable d a hx).sub (hj.div_const (d.totient : ℝ))).congr
  intro t ht
  rw [Set.uIoc_of_le hx] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  dsimp [thetaError]
  rw [sub_div]
  simp [field]


theorem countError_sub_eq (d a : ℕ) {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    countError d a x - countError d a y =
      thetaError d a x / log x - thetaError d a y / log y +
      ∫ t in y..x, thetaError d a t / (t * log t ^ 2) := by
  rw [← intervalIntegral.integral_interval_sub_left (kernel_integrable d a (hy.trans hyx))
    (kernel_integrable d a hy)]
  unfold countError thetaError
  rw [count_sub_integral_eq d a (hy.trans hyx), count_sub_integral_eq d a hy]
  ring


end GoldbachResidueAbel

namespace GoldbachResidueAbel
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

noncomputable def psi (d a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), vonMangoldt n

theorem psi_sub_theta_eq (d a : ℕ) (x : ℝ) :
    psi d a x - theta d a x =
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ Nat.ModEq d n a), vonMangoldt n := by
  rw [theta_eq_sum, psi]
  have hi : Icc (1 : ℕ) ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    exact Finset.Icc_succ_left_eq_Ioc 0 _
  rw [hi, Nat.range_succ_eq_Icc_zero]
  simp only [sum_filter]
  have tweak : (∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime ∧ Nat.ModEq d n a then log (n:ℝ) else 0) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, if n.Prime ∧ Nat.ModEq d n a then log (n:ℝ) else 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩ : 0 ∈ Icc 0 ⌊x⌋₊)]
    simp [Finset.Icc_erase_left]
  rw [tweak, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by
    by_cases hp : n.Prime <;> by_cases ha : Nat.ModEq d n a <;>
      simp [hp, ha, vonMangoldt_apply_prime]

theorem psi_sub_theta_in_class (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ psi d a x - theta d a x ∧ psi d a x - theta d a x ≤
      log 4 * sqrt x + 2 * x ^ (1/3 : ℝ) * log x := by
  rw [psi_sub_theta_eq]
  refine ⟨sum_nonneg (fun n _ => vonMangoldt_nonneg), ?_⟩
  apply le_trans _ (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx).2
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hi, hp, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, hp⟩
  · exact fun n _ _ => vonMangoldt_nonneg


theorem thetaError_interval_of_psi (d a : ℕ) {x B : ℝ} (hx : 2 ≤ x)
    (hpsi : |psi d a x - x / d.totient| ≤ B) :
    -B - (log 4 * sqrt x + 2 * x ^ (1/3 : ℝ) * log x) ≤ thetaError d a x ∧
      thetaError d a x ≤ B := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hpsi
  obtain ⟨hpos,hloss⟩ := psi_sub_theta_in_class d a hx
  unfold thetaError
  constructor <;> linarith


end GoldbachResidueAbel

namespace GoldbachExplicitCoefficient

noncomputable def liTwo : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' n : ℕ, Real.log 2 ^ (n + 1) / ((n + 1 : ℕ) * (n + 1).factorial)

noncomputable def coefficient (x : ℝ) : ℝ :=
  3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log x) +
    6 / Real.log x ^ 2 + liTwo / (Real.sqrt x * Real.log x)

theorem liTwo_nonneg : 0 ≤ liTwo := by
  have hlog : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log 2 := by linarith
  have hi : (Real.log 2)⁻¹ ≤ (3 / 2 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 3) hlog
    norm_num [one_div] at h
    exact h
  have hll := Real.one_sub_inv_le_log_of_pos hp
  have hs : 0 ≤ ∑' n : ℕ,
      Real.log 2 ^ (n + 1) / ((n + 1 : ℕ) * (n + 1).factorial) := by
    apply tsum_nonneg
    intro n
    positivity
  unfold liTwo
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem coefficient_antitone {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    coefficient y ≤ coefficient x := by
  have hx0 : 0 < x := by linarith
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hly : 0 < Real.log y := Real.log_pos hy
  have hl : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hs : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have h1 : (6 + 1 / Real.pi) / (4 * Real.log y) ≤
      (6 + 1 / Real.pi) / (4 * Real.log x) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have h2 : 6 / Real.log y ^ 2 ≤ 6 / Real.log x ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have h3 : liTwo / (Real.sqrt y * Real.log y) ≤
      liTwo / (Real.sqrt x * Real.log x) := by
    apply div_le_div_of_nonneg_left liTwo_nonneg (by positivity)
    exact mul_le_mul hs hl hlx.le (Real.sqrt_nonneg y)
  unfold coefficient
  linarith

theorem uniform_bound_of_pointwise {x₀ x error : ℝ}
    (h₀ : 1 < x₀) (hx : x₀ ≤ x)
    (hpoint : |error| ≤ coefficient x * Real.sqrt x * Real.log x) :
    |error| ≤ coefficient x₀ * Real.sqrt x * Real.log x := by
  have hx1 : 1 < x := lt_of_lt_of_le h₀ hx
  exact hpoint.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coefficient_antitone h₀ hx) (Real.sqrt_nonneg x))
    (Real.log_pos hx1).le)

end GoldbachExplicitCoefficient

namespace GoldbachResidueAbel
open Real Finset MeasureTheory GoldbachExplicitCoefficient


theorem elementary_anchor {d a : ℕ} {y : ℝ} (hd : 0 < d) (hy : 100 ≤ y) :
    |countError d a y| + |thetaError d a y / log y| ≤ 4*y := by
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ log y := by
    have h := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ y by linarith)
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  have hp : (1:ℝ) ≤ d.totient := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hm : 0 ≤ y / d.totient := by positivity
  have hmy : y / d.totient ≤ y := div_le_self hy0.le hp
  let S := (range (⌊y⌋₊+1)).filter (fun n => n.Prime ∧ Nat.ModEq d n a)
  have hc : (S.card : ℝ) ≤ 2*y := by
    have h : S.card ≤ ⌊y⌋₊+1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have hh : (S.card:ℝ) ≤ (⌊y⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith [Nat.floor_le hy0.le]
  have ht : 0 ≤ theta d a y := by
    rw [theta_eq_sum]
    apply sum_nonneg
    intro p h
    exact log_nonneg (by exact_mod_cast (mem_filter.mp h).2.1.one_le)
  have ht' : theta d a y ≤ 2*y*log y := by
    rw [theta_eq_sum]
    calc
      _ ≤ ∑ _p ∈ S, log y := by
        apply sum_le_sum
        intro p h
        obtain ⟨hm, hpr, _⟩ := mem_filter.mp h
        apply log_le_log (by exact_mod_cast hpr.pos)
        exact (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm) : (p:ℝ) ≤ (⌊y⌋₊:ℝ)).trans (Nat.floor_le hy0.le)
      _ = S.card * log y := by simp
      _ ≤ _ := by gcongr
  have hy2 : (2:ℝ) ≤ y := by linarith
  have ib : (∫ t in (2:ℝ)..y, 1/log t) ≤ 2*y := by
    have hi : IntervalIntegrable (fun t:ℝ => 1/log t) volume 2 y := by
      apply ContinuousOn.intervalIntegrable
      intro t h
      rw [Set.uIcc_of_le hy2] at h
      exact (continuousAt_const.div (continuousAt_log (by linarith [h.1]))
        (log_pos (by linarith [h.1])).ne').continuousWithinAt
    have h := intervalIntegral.integral_mono_on hy2 hi
      (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ => (2:ℝ)) volume 2 y) (fun t h => by
        have hl := log_le_log (by norm_num : (0:ℝ)<2) h.1
        apply (div_le_iff₀ (log_pos (by linarith [h.1]))).2
        linarith [log_two_gt_d9])
    rw [intervalIntegral.integral_const] at h
    simpa [smul_eq_mul] using h.trans (by simp [smul_eq_mul]; linarith)
  have ip : 0 ≤ ∫ t in (2:ℝ)..y, 1/log t := intervalIntegral.integral_nonneg hy2
    (fun t h => one_div_nonneg.mpr (log_nonneg (by linarith [h.1])))
  have hdv := div_le_self ip hp
  have hD : |countError d a y| ≤ 2*y := by
    change |(S.card:ℝ) - _| ≤ _
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) S.card],
      by linarith [div_nonneg ip (by positivity : (0:ℝ)≤d.totient)]⟩
  have hT : |thetaError d a y / log y| ≤ 2*y := by
    rw [abs_div, abs_of_pos (by linarith : 0 < log y), div_le_iff₀ (by linarith : 0 < log y)]
    unfold thetaError
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hy0.le (sub_nonneg.mpr hly)]
  linarith


def GmAt (d a : ℕ) (t : ℝ) : Prop :=
  |psi d a t - t / d.totient| ≤ sqrt t *
    (log t ^ 2 / (8 * π) + log (d:ℝ) * log t / (2 * π) +
     (3/4 : ℝ) * log t + (1/2 : ℝ) * log (d:ℝ))

private theorem log_four_upper : log 4 ≤ 2 := by
  rw [show (4:ℝ)=2^2 by norm_num, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [log_two_lt_d9]

private theorem broad_theta {d a : ℕ} {t : ℝ} (ht : 100 ≤ t) (hl : 12 ≤ log t)
    (hd : 0 < d) (hdle : (d:ℝ) ≤ t) (hgm : GmAt d a t) :
    |thetaError d a t| ≤ (1/2:ℝ) * sqrt t * log t ^ 2 := by
  have ht0 : (0:ℝ)<t := by linarith
  have hL : 0 ≤ log t := by linarith
  have hdlog := log_le_log (by exact_mod_cast hd : (0:ℝ)<d) hdle
  have c1 : (1:ℝ)/(8*π) ≤ 1/24 := by rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_three]
  have c2 : (1:ℝ)/(2*π) ≤ 1/6 := by rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_three]
  have hB : |psi d a t - t / d.totient| ≤ sqrt t * ((5/24:ℝ)*log t^2 + 5/4*log t) := by
    apply hgm.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdlog hL)
      (by positivity : 0 ≤ 2*π)
    have h1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg (log t))
    have h3 := mul_le_mul_of_nonneg_right c2 (sq_nonneg (log t))
    linear_combination h1 + h2 + h3 + (1/2)*hdlog
  have hc : t ^ (1/3:ℝ) ≤ sqrt t := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨hlo,hhi⟩ := thetaError_interval_of_psi d a (by linarith) hB
  have hcost : 2*t^(1/3:ℝ)*log t ≤ 2*sqrt t*log t := by gcongr
  have hh : (5/24:ℝ)*log t^2 + 5/4*log t + log 4 + 2*log t ≤ 1/2 * log t^2 := by
    nlinarith [log_four_upper, mul_nonneg (sub_nonneg.mpr hl) hL]
  have hsum := mul_le_mul_of_nonneg_left hh (sqrt_nonneg t)
  apply abs_le.mpr
  constructor
  · linear_combination hlo + hsum + hcost
  · have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
    have haux : 0 ≤ sqrt t*(log 4 + 2*log t) := by positivity
    linear_combination hhi + hsum + haux

private theorem scale_facts {x : ℝ} (hx : 4*(10:ℝ)^18 ≤ x) :
    let y := x^(1/3:ℝ)
    100 ≤ y ∧ 12 ≤ log y ∧ 36 ≤ log x ∧ 100*y ≤ sqrt x ∧ y ≤ x := by
  let y := x^(1/3:ℝ)
  change 100 ≤ y ∧ _
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := rpow_pos_of_pos hx0 _
  have hy3 : y ^ 3 = x := by
    dsimp [y]; rw [← rpow_mul_natCast hx0.le]; norm_num
  have hymin : (10:ℝ)^6 ≤ y := by
    apply le_of_not_gt
    intro hh
    have h := pow_lt_pow_left₀ hh hy0.le (by decide : (3:ℕ) ≠ 0)
    rw [hy3] at h
    linarith
  have hlog := log_le_log (by norm_num : (0:ℝ)<2^18) (show (2:ℝ)^18 ≤ y by linarith)
  rw [log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hly : 12 ≤ log y := by linarith [log_two_gt_d9]
  have hrel : log y = (1/3:ℝ)*log x := log_rpow hx0 _
  have hs : 100*y ≤ sqrt x := by
    apply (le_sqrt (by positivity) hx0.le).2
    rw [← hy3]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ y-10000 by linarith)]
  exact ⟨by linarith, hly, by linarith, hs, rpow_le_self_of_one_le (by linarith) (by norm_num)⟩


private theorem abel_remainder {d a : ℕ} {y x K : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hbound : ∀ t ∈ Set.Icc y x, |thetaError d a t| ≤ K * sqrt t * log t ^ 2) :
    |∫ t in y..x, thetaError d a t / (t * log t ^ 2)| ≤ 2*K*sqrt x - 2*K*sqrt y := by
  have hlog {t : ℝ} (ht : y ≤ t) : 0 < log t := log_pos (by linarith)
  have pos {t : ℝ} (ht : t ∈ Set.uIcc y x) : 0 < t := by
    rw [Set.uIcc_of_le hyx] at ht
    linarith [ht.1]
  have hmajor : IntervalIntegrable (fun t => K / sqrt t) volume y x := by
    exact ContinuousOn.intervalIntegrable fun t ht =>
      (continuousAt_const.div continuous_sqrt.continuousAt (sqrt_pos.2 (pos ht)).ne').continuousWithinAt
  have hprimitive : (∫ t in y..x, K / sqrt t) = 2*K*sqrt x - 2*K*sqrt y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2*K*sqrt t) _ hmajor
    intro t ht
    convert (hasDerivAt_sqrt (pos ht).ne').const_mul (2*K) using 1 <;> ring
  have hint : |∫ t in y..x, thetaError d a t / (t * log t ^ 2)| ≤
      2*K*sqrt x - 2*K*sqrt y := by
    rw [← hprimitive, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hyx _ hmajor
    apply Filter.Eventually.of_forall
    intro t ht
    have hl := hlog ht.1.le
    have ht0 : 0 < t := by linarith [ht.1]
    have hs := sqrt_pos.2 ht0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht0 (sq_pos_of_pos hl))]
    calc
      _ ≤ (K * sqrt t * log t ^ 2) / (t * log t ^ 2) :=
        div_le_div_of_nonneg_right (hbound t ⟨ht.1.le,ht.2⟩) (by positivity)
      _ = K / sqrt t := by field_simp; rw [sq_sqrt ht0.le]
  exact hint



theorem cube_estimate_of_two_psi_bounds {d a : ℕ} {X x : ℝ}
    (hX : 4*(10:ℝ)^18 ≤ X) (hXx : X ≤ x) (hd : 3 ≤ d)
    (hc : (d:ℝ) ≤ x^(1/3:ℝ))
    (hwindow : ∀ t ∈ Set.Icc (x^(1/3:ℝ)) x, (d:ℝ) < sqrt t →
      |psi d a t - t / d.totient| ≤ (2/5:ℝ)*sqrt t*log t^2)
    (hend : |psi d a x - x / d.totient| ≤
      sqrt x * (3/(8*π)*log x^2 + (2/5:ℝ)*log x)) :
    |countError d a x| ≤ coefficient X * sqrt x * log x := by
  let y := x^(1/3:ℝ)
  obtain ⟨hy,hly,hL,hyS,hyx⟩ := scale_facts (hX.trans hXx)
  change 100 ≤ y at hy
  change 12 ≤ log y at hly
  change 100*y ≤ sqrt x at hyS
  change y ≤ x at hyx
  have hd0 : 0 < d := by omega
  have hx0 : 0 < x := by linarith
  have hS := sqrt_nonneg x
  have hlx : 0 < log x := by linarith
  have window (t : ℝ) (ht : t ∈ Set.Icc y x) :
      |thetaError d a t| ≤ (1/2:ℝ)*sqrt t*log t^2 := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt := hly.trans (log_le_log (by linarith) ht.1)
    by_cases hs : (d:ℝ) < sqrt t
    · obtain ⟨hlo,hhi⟩ := thetaError_interval_of_psi d a (by linarith [ht.1] : 2 ≤ t) (hwindow t ht hs)
      have hratio : 4*t^(1/3:ℝ) ≤ sqrt t := by
        rw [← log_le_log_iff (by positivity) (sqrt_pos.mpr ht0),
          log_mul (by norm_num) (rpow_pos_of_pos ht0 _).ne', log_rpow ht0, log_sqrt ht0.le]
        linarith [log_four_upper]
      have hsquare : log 4 + (1/2:ℝ)*log t ≤ (1/10:ℝ)*log t^2 := by
        nlinarith [log_four_upper, mul_nonneg (sub_nonneg.mpr hlt) (by linarith : 0 ≤ log t)]
      have ha := mul_le_mul_of_nonneg_left hsquare (sqrt_nonneg t)
      have hb := mul_le_mul_of_nonneg_right hratio (by linarith : 0 ≤ log t)
      apply abs_le.mpr
      constructor
      · linear_combination hlo + ha + (1/2)*hb
      · nlinarith [mul_nonneg (sqrt_nonneg t) (sq_nonneg (log t))]
    · exact broad_theta (by linarith [ht.1]) hlt hd0 (hc.trans ht.1)
        (Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc t d a (by linarith [ht.1]) (le_of_not_gt hs))
  have hrem := abel_remainder (d:=d) (a:=a) (K:=1/2) (by linarith : 2 ≤ y) hyx window
  have hanch := elementary_anchor (a:=a) hd0 hy
  obtain ⟨hlo,hhi⟩ := thetaError_interval_of_psi d a (by linarith : 2 ≤ x) hend
  have he : |thetaError d a x / log x| ≤ sqrt x * (3/(8*π)*log x + 1/2) := by
    rw [abs_div, abs_of_pos hlx, div_le_iff₀ hlx]
    have ha := mul_le_mul_of_nonneg_left
      (show log 4 + (2/100:ℝ)*log x ≤ (1/10:ℝ)*log x by linarith [log_four_upper]) hS
    have hb := mul_le_mul_of_nonneg_right hyS hlx.le
    dsimp [y] at hb
    apply abs_le.mpr
    constructor
    · linear_combination hlo + ha + (1/50)*hb
    · nlinarith [mul_nonneg hS hlx.le]
  have heq := countError_sub_eq d a (by linarith : 2 ≤ y) hyx
  have tri := abs_add_le (countError d a y) (countError d a x - countError d a y)
  rw [add_sub_cancel, heq] at tri
  have hsum := abs_add_le (thetaError d a x / log x - thetaError d a y / log y)
    (∫ t in y..x, thetaError d a t / (t * log t ^ 2))
  have hsub := abs_sub (thetaError d a x / log x) (thetaError d a y / log y)
  have hraw : |countError d a x| ≤ sqrt x * (3/(8*π)*log x + 77/50) := by
    linarith [sqrt_nonneg y]
  apply uniform_bound_of_pointwise (by linarith : 1 < X) hXx
  apply hraw.trans
  have hp : (1/4:ℝ) ≤ 1/π := by apply (le_div_iff₀ pi_pos).2; linarith [pi_lt_four]
  have hv : (6+1/π)/(4*log x)*log x = (6+1/π)/4 := by field_simp
  have h6 : 0 ≤ (6/log x^2)*log x := by positivity
  have hli := mul_nonneg (div_nonneg liTwo_nonneg (by positivity : 0 ≤ sqrt x * log x)) hlx.le
  have hcoef : 3/(8*π)*log x + 77/50 ≤ coefficient x * log x := by
    unfold coefficient
    rw [add_mul, add_mul, add_mul, hv]
    linarith
  simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_left hcoef hS
end GoldbachResidueAbel

namespace GoldbachCharacterMean
open Finset Real
open ArithmeticFunction (vonMangoldt)

abbrev HalfPlaneGRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

noncomputable def budget (t : ℝ) (d : ℕ) : ℝ := sqrt t *
  (log t^2/(8*π) + log (d:ℝ)*log t/(2*π) + (3/4:ℝ)*log t + (1/2:ℝ)*log (d:ℝ))

noncomputable def error (t : ℝ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod d)) -
    (t:ℂ) / d.totient * ∑ b : ZMod d, χ b

theorem principal_le_budget (hg : HalfPlaneGRH) {t : ℝ} {d : ℕ} [NeZero d]
    (ht : 100 ≤ t) (hd : 3 ≤ d) (hs : (d:ℝ) < sqrt t) :
    ‖error t (1 : DirichletCharacter ℂ d)‖ ≤ budget t d := by
  have hRH : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hre hs
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hg 1 1 s hre (Or.inr hs)
  have hS := Conjectures.Goldbach.RhSchoenfeldPsi hRH t (by linarith)
  have h1 (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  have hloss := Conjectures.Goldbach.GmPrimitiveEulerLoss d 1 1 1 (one_dvd d) (fun n hn => by
    rw [h1, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hn)]) t (by linarith)
  simp only [h1, mul_one, ← Complex.ofReal_sum] at hloss
  have hφ : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<d)).ne'
  unfold error
  rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, div_mul_cancel₀ _ hφ]
  have hSC : ‖((∑ n ∈ Icc 1 ⌊t⌋₊, vonMangoldt n : ℝ):ℂ) - (t:ℂ)‖ ≤
      sqrt t * log t^2 / (8*π) := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hS
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add hloss hSC).trans
  have hcard : (d.primeFactors.card:ℝ) ≤ (d:ℝ) := by
    have hsub : d.primeFactors ⊆ Icc 1 d := fun p hp => mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
    exact_mod_cast (show d.primeFactors.card ≤ d by simpa using card_le_card hsub)
  have hL : 0 ≤ log t := log_nonneg (by linarith)
  have hD : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hx : 10 ≤ sqrt t := by apply (le_sqrt (by norm_num) (by linarith)).2; linarith
  have hprime : (d.primeFactors.card:ℝ) ≤ sqrt t * (log (d:ℝ)/(2*π)+3/4) := by
    by_cases h8 : 8 ≤ d
    · have hl := log_le_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3 ≤ d by exact_mod_cast h8)
      rw [log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      have hq : 1/4 ≤ log (d:ℝ)/(2*π) := by
        rw [le_div_iff₀ (by positivity)]; linarith [log_two_gt_d9, pi_lt_four]
      exact hcard.trans (hs.le.trans (le_mul_of_one_le_right (sqrt_nonneg _) (by linarith)))
    · have hd7 : (d:ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
      have hz : 0 ≤ sqrt t * (log (d:ℝ)/(2*π)) := by positivity
      nlinarith
  unfold budget
  have hz : 0 ≤ sqrt t * log (d:ℝ) := by positivity
  linear_combination mul_le_mul_of_nonneg_right hprime hL + (1/2)*hz
end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

noncomputable def twist {d : ℕ} (t : ℝ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod d)

theorem factor_count_log {k : ℕ} (hk : 0 < k) :
    (k.primeFactors.card:ℝ) * log 2 ≤ log k := by
  have bound : 2 ^ k.primeFactors.card ≤ k := calc
    _ = ∏ _p ∈ k.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ k.primeFactors, p := prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd _)
  have h := log_le_log (by positivity : (0:ℝ)<(2:ℝ)^k.primeFactors.card)
    (show (2:ℝ)^k.primeFactors.card ≤ k by exact_mod_cast bound)
  simpa only [log_pow] using h
end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

noncomputable def cutoff (δ w : ℝ) : ℝ :=
  if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ)^2/(2*δ^2)
  else if w < δ then (δ-w)^2/(2*δ^2) else 0

private theorem cutoff_half (δ w : ℝ) (hδ : 0 < δ) :
    |(if w ≤ 0 then (1:ℝ) else 0) - cutoff δ w| ≤ 1/2 := by
  unfold cutoff
  split_ifs <;> norm_num <;> try linarith
  all_goals rw [abs_le]; constructor <;> field_simp <;> nlinarith

noncomputable def smoothedTwist {d : ℕ} (x δ : ℝ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Icc 1 ⌊exp δ * x⌋₊,
    ((vonMangoldt n * cutoff δ (log ((n:ℝ)/x)) : ℝ):ℂ) * χ (n:ZMod d)

theorem unsmoothing_edge_bound {d : ℕ} (χ : DirichletCharacter ℂ d)
    {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    ‖twist x χ - smoothedTwist x δ χ‖ ≤
      (exp δ * x - exp (-δ)*x + 1) * (log x + δ)/2 := by
  let U := exp δ * x
  let L := exp (-δ) * x
  let A := Icc 1 ⌊U⌋₊
  let E := Ioc ⌊L⌋₊ ⌊U⌋₊
  have hx0 : 0 < x := by linarith
  have hU : x ≤ U := le_mul_of_one_le_left hx0.le ((one_le_exp_iff).2 hδ.le)
  have hL : L ≤ x := mul_le_of_le_one_left hx0.le ((exp_le_one_iff).2 (by linarith))
  have hL0 : 0 ≤ L := mul_nonneg (exp_pos _).le hx0.le
  have hfl := Nat.floor_le_floor (hL.trans hU)
  have logU : log U = log x + δ := by
    dsimp [U]; rw [log_mul (exp_pos _).ne' hx0.ne', log_exp, add_comm]
  have hlog : 0 ≤ log x + δ := add_nonneg (log_nonneg hx) hδ.le
  let z (n : ℕ) : ℝ := if (n:ℝ) ≤ x then 1 else 0
  have htr : twist x χ = ∑ n ∈ A, ((vonMangoldt n * z n:ℝ):ℂ) * χ (n:ZMod d) := by
    unfold twist
    have hsub : Icc 1 ⌊x⌋₊ ⊆ A := Icc_subset_Icc_right (Nat.floor_le_floor hU)
    calc
      _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ((vonMangoldt n * z n:ℝ):ℂ) * χ (n:ZMod d) := by
        apply sum_congr rfl
        intro n hn
        have hnx := (Nat.le_floor_iff hx0.le).mp (mem_Icc.mp hn).2
        simp [z,hnx]
      _ = _ := by
        apply sum_subset hsub
        intro n hn hn'
        have hnx : ¬(n:ℝ) ≤ x := fun h => hn' (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor h⟩)
        simp [z,hnx]
  let v (n:ℕ) := cutoff δ (log ((n:ℝ)/x))
  let Δ (n:ℕ) := ((vonMangoldt n * (z n - v n) : ℝ):ℂ) * χ (n:ZMod d)
  have diff : twist x χ - smoothedTwist x δ χ = ∑ n ∈ A, Δ n := by
    rw [htr]; unfold smoothedTwist
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [Δ, v, A, U]
    push_cast
    ring
  have hpoint (n:ℕ) (hn : n ∈ A) : ‖Δ n‖ ≤ if n ∈ E then (log x + δ)/2 else 0 := by
    obtain ⟨hn1,hnU⟩ := mem_Icc.mp hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have hdiv := div_pos hn0 hx0
    have cut_eq : (log ((n:ℝ)/x) ≤ 0) ↔ (n:ℝ) ≤ x := by
      rw [log_nonpos_iff hdiv.le, div_le_one hx0]
    by_cases he : n ∈ E
    · rw [ite_eq_left he]
      have hhalf := cutoff_half δ (log ((n:ℝ)/x)) hδ
      simp only [cut_eq] at hhalf
      change |z n - v n| ≤ 1/2 at hhalf
      have hw := vonMangoldt_le_log (n:=n)
      have hln := log_le_log hn0 ((Nat.le_floor_iff (hx0.le.trans hU)).mp hnU)
      rw [logU] at hln
      calc
        ‖Δ n‖ = |vonMangoldt n| * |z n-v n| * ‖χ (n:ZMod d)‖ := by
          dsimp only [Δ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        _ ≤ (log x + δ) * (1/2) * 1 := by
          rw [abs_of_nonneg vonMangoldt_nonneg]; gcongr
          all_goals first | exact hw.trans hln | exact χ.norm_le_one _
        _ = _ := by ring
    · rw [ite_eq_right he]
      have hnL : n ≤ ⌊L⌋₊ := le_of_not_gt fun h => he (mem_Ioc.mpr ⟨h,hnU⟩)
      have hnL' := (Nat.le_floor_iff hL0).mp hnL
      have hlw : log ((n:ℝ)/x) ≤ -δ := (log_le_iff_le_exp hdiv).2
        ((div_le_iff₀ hx0).2 hnL')
      simp [Δ,z,v,cutoff,hnL'.trans hL,hlw]
  have ec : (E.card:ℝ) ≤ U-L+1 := by
    dsimp [E]; rw [Nat.card_Ioc, Nat.cast_sub hfl]
    linarith [Nat.floor_le (hx0.le.trans hU), Nat.lt_floor_add_one L]
  have hEA : E ⊆ A := fun n hn => mem_Icc.mpr
    ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩
  rw [diff]
  calc
    _ ≤ ∑ n ∈ A, (if n ∈ E then (log x + δ)/2 else 0) :=
      (norm_sum_le _ _).trans (sum_le_sum hpoint)
    _ = (E.card:ℝ) * ((log x + δ)/2) := by
      rw [← sum_filter]
      have hset : A.filter (· ∈ E) = E := by ext n; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hEA h)
      simp [hset]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right ec (by positivity : 0 ≤ (log x+δ)/2)
      dsimp [U,L] at this
      linarith



theorem unsmoothing_large_scale {d : ℕ} (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 10^6 ≤ x) :
    ‖twist x χ - smoothedTwist x (1/(4*sqrt x)) χ‖ ≤
      (251/1000:ℝ)*sqrt x*log x := by
  let δ := 1/(4*sqrt x)
  have hx0 : 0 ≤ x := by linarith
  have hs : 1000 ≤ sqrt x := (le_sqrt (by norm_num) hx0).2 (by linarith)
  have hs0 : 0 < sqrt x := by linarith
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdsmall : δ ≤ 1/4000 := by
    dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hmin : 1-δ ≤ exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hprod := mul_le_mul_of_nonneg_right hmin (exp_pos δ).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hprod
  have he : exp δ ≤ 1001/1000 := by
    have := mul_le_mul_of_nonneg_right hdsmall (exp_pos δ).le
    nlinarith
  have he' : exp δ ≤ 1+(1001/1000)*δ := by
    have := mul_le_mul_of_nonneg_right he hd.le
    linarith
  have hwidth := mul_le_mul_of_nonneg_right (sub_le_sub he' hmin) hx0
  have hdx : δ*x = sqrt x/4 := by
    dsimp [δ]; field_simp; nlinarith [sq_sqrt hx0]
  have hcount : exp δ*x-exp (-δ)*x+1 ≤ (401/800)*sqrt x := by nlinarith
  have hlog : 3 ≤ log x := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2^5) (by linarith : (2:ℝ)^5 ≤ x)
    rw [log_pow] at ht
    norm_num at ht
    linarith [log_two_gt_d9]
  have hlog' : log x+δ ≤ (10001/10000)*log x := by linarith
  have h := mul_le_mul hcount hlog' (by linarith) (by positivity)
  apply (unsmoothing_edge_bound χ (by linarith : 1 ≤ x) hd).trans
  nlinarith [mul_nonneg (sqrt_nonneg x) (by linarith : 0 ≤ log x)]
end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Real DirichletCharacter Finset

theorem primitive_zero_re_half (hg : HalfPlaneGRH) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : LFunction χ s = 0) : s.re = 1/2 := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at h0
  have hs1 : s ≠ 1 := by intro h; simp [h] at h1
  have hs' : 1-s ≠ 1 := by intro h; apply hs0; linear_combination -h
  have hγ : gammaFactor χ s ≠ 0 := by
    unfold gammaFactor
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos h0
    · apply Complex.Gammaℝ_ne_zero_of_re_pos; simp; linarith
  have hΛ : completedLFunction χ s = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hs0), div_eq_zero_iff] at hz
    exact hz.resolve_right hγ
  have hΛ' := hχ.inv.completedLFunction_one_sub s
  simp only [inv_inv, hΛ, mul_zero] at hΛ'
  have hz' : LFunction χ⁻¹ (1-s) = 0 := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl (sub_ne_zero.mpr (Ne.symm hs1))),
      hΛ', zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun h => hg q χ s h (Or.inr hs1) hz
  · apply le_of_not_gt
    intro h
    exact hg q χ⁻¹ (1-s) (by rw [Complex.sub_re, Complex.one_re]; linarith) (Or.inr hs') hz'

noncomputable def mellinWeight (δ : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp (((δ/2:ℝ):ℂ)*s) - Complex.exp (((-(δ/2):ℝ):ℂ)*s))/((δ:ℂ)*s))^2

noncomputable def zeroHeightWeight (δ v : ℝ) : ℝ :=
  let r := sqrt (1/4 + v^2)
  min (exp (δ/2)) (4*exp (δ/2)/(δ^2*r^2)) / r


theorem primitive_zero_sum_le (hg : HalfPlaneGRH) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (Z : Finset ℂ)
    (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0) :
    ‖∑ s ∈ Z, ((analyticOrderNatAt (LFunction χ) s : ℕ):ℂ) *
      (x:ℂ)^s * mellinWeight δ s / s‖ ≤
      sqrt x * ∑ s ∈ Z, (analyticOrderNatAt (LFunction χ) s:ℝ) *
        zeroHeightWeight δ |s.im| := by
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro s hs
  obtain ⟨h0,h1,hz⟩ := hZ s hs
  have hc := primitive_zero_re_half hg hχ h0 h1 hz
  have hs0 : s ≠ 0 := by intro h; simp [h] at h0
  have hr : sqrt (1/4 + |s.im|^2) = ‖s‖ := by
    rw [sq_abs, ← Real.sqrt_sq (norm_nonneg s)]
    congr 1
    nlinarith [Complex.sq_norm_sub_sq_im s]
  have hk := Conjectures.Goldbach.GmSmoothingKernelMellin δ s hδ hs0
  dsimp only at hk
  obtain ⟨hEq,hBound⟩ := hk
  rw [hEq, hc, abs_of_pos (by norm_num : (0:ℝ)<1/2),
    show δ*(1/2)=δ/2 by ring] at hBound
  have hxpow : ‖(x:ℂ)^s‖ = sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hc, Real.sqrt_eq_rpow]
  simp only [norm_div, norm_mul, Complex.norm_natCast, hxpow, zeroHeightWeight, hr]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBound (by positivity)) (norm_nonneg s))
  exact le_of_eq (by ring)

end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Finset Real MeasureTheory Set

private def clip (a b v : ℝ) := min b (max a v)

private theorem integrate_above_height (a b v : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ t in a..b, (Ioi v).indicator g t) = ∫ t in clip a b v..b, g t := by
  rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    intervalIntegral.integral_of_le (show clip a b v ≤ b from min_le_left _ _)]
  suffices heq : Ioi v ∩ Set.Ioc a b = Set.Ioc (clip a b v) b by rw [heq]
  by_cases hv : v ≤ b
  · rw [clip, min_eq_right (max_le hab hv)]
    ext t
    simp [max_lt_iff, and_left_comm, and_assoc, and_comm]
  · have h : b ≤ max a v := (le_of_not_ge hv).trans (le_max_right _ _)
    rw [clip, min_eq_left h, Set.Ioc_self]
    ext t
    simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, mem_empty_iff_false, iff_false]
    intro ht; linarith [ht.1,ht.2.2]

private noncomputable def belowHeight {ι : Type*} (S : Finset ι) (v m : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, if v i < t then m i else 0

private theorem layer_bound {ι : Type*} (S : Finset ι) (v m : ι → ℝ) {a b : ℝ}
    (hab : a ≤ b) {g U F : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hgu : IntervalIntegrable (fun t => U t * g t) volume a b)
    (hpos : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hu : ∀ t ∈ Icc a b, belowHeight S v m t ≤ U t)
    (hprimitive : ∀ z ∈ Icc a b, (∫ t in z..b, g t) = F z - F b) :
    ∑ i ∈ S, m i * (F (clip a b (v i)) - F b) ≤ ∫ t in a..b, U t * g t := by
  classical
  let f (i : ι) (t : ℝ) := m i * (Ioi (v i)).indicator g t
  have hf (i : ι) : IntervalIntegrable (f i) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg |>.indicator measurableSet_Ioi).const_mul _
  have hfi (i : ι) : (∫ t in a..b, f i t) = m i*(F (clip a b (v i))-F b) := by
    rw [show (∫ t in a..b, f i t) = _ from intervalIntegral.integral_const_mul _ _,
      integrate_above_height _ _ _ hab, hprimitive]
    exact ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  calc
    _ = ∑ i ∈ S, ∫ t in a..b, f i t := sum_congr rfl fun i _ => (hfi i).symm
    _ = ∫ t in a..b, ∑ i ∈ S, f i t := (intervalIntegral.integral_finsetSum (fun i _ => hf i)).symm
    _ ≤ _ := by
      have hi : IntervalIntegrable (fun t => ∑ i ∈ S, f i t) volume a b := by
        rw [show (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, f i by funext t; simp only [Finset.sum_apply]]
        exact IntervalIntegrable.sum S (fun i _ => hf i)
      apply intervalIntegral.integral_mono_on hab hi hgu
      intro t ht
      calc
        _ = belowHeight S v m t * g t := by
          rw [belowHeight, sum_mul]
          apply sum_congr rfl
          intro i _
          by_cases h : v i < t <;> simp [f, Set.indicator, h]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hu t ht) (hpos t ht)

private theorem inv_layer {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1/t^2) = 1/a-1/b := by
  have h : (∫ t in a..b, 1/t^2) = -(1/b) - -(1/a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(1/t))
    · intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 := ha.trans_le ht.1
      convert ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht0.ne').neg using 1
      ring
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 := ha.trans_le ht.1
      fun_prop (disch := positivity)
  linarith

private theorem cube_layer {a b H : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, 3*H^2/t^4) = H^2/a^3-H^2/b^3 := by
  have h : (∫ t in a..b, 3*H^2/t^4) = -(H^2/b^3) - -(H^2/a^3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(H^2/t^3))
    · intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 := ha.trans_le ht.1
      convert ((hasDerivAt_const t (H^2)).div (hasDerivAt_pow 3 t) (by positivity)).neg using 1
      field_simp
      ring
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht0 := ha.trans_le ht.1
      fun_prop (disch := positivity)
  linarith

noncomputable def countHeight {ι : Type*} (S : Finset ι) (v m : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, if v i ≤ t then m i else 0

private noncomputable def piece (H v : ℝ) :=
  if v ≤ 2 then 2 else if v ≤ H then 1/v else H^2/v^3

private theorem weight_piece {δ v : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v) :
    zeroHeightWeight δ v ≤ exp (δ/2) * piece (2/δ) v := by
  let r := sqrt (1/4+v^2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = 1/4+v^2 := sq_sqrt (by positivity)
  have hh : 1/2 ≤ r := by nlinarith [sq_nonneg v]
  have hvr : v ≤ r := by nlinarith
  change min _ (4*exp (δ/2)/(δ^2*r^2)) / r ≤ _
  unfold piece
  split_ifs with h h'
  · apply (div_le_iff₀ hr).2
    apply (min_le_left _ _).trans
    nlinarith [mul_le_mul_of_nonneg_left hh (exp_pos (δ/2)).le]
  · have hv0 : 0 < v := by linarith
    apply (div_le_div_of_nonneg_right (min_le_left _ _) hr.le).trans
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (exp_pos _).le hv0 hvr
  · have hv0 : 0 < v := by linarith
    apply (div_le_div_of_nonneg_right (min_le_right _ _) hr.le).trans
    have hcube := pow_le_pow_left₀ hv hvr 3
    calc
      _ = (4*exp (δ/2)/δ^2) / r^3 := by ring
      _ ≤ (4*exp (δ/2)/δ^2) / v^3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
      _ = _ := by ring

private theorem piece_layers {H T v : ℝ} (hH : 2 ≤ H) (hT : H ≤ T) (hv : v ≤ T) :
    piece H v = (if v ≤ 2 then 3/2 else 0) +
      (1/clip 2 H v - 1/H) + (H^2/(clip H T v)^3-H^2/T^3) + H^2/T^3 := by
  have hH0 : 0 < H := by linarith
  have he : H^2/H^3 = 1/H := by field_simp
  by_cases h : v ≤ 2
  · simp [piece,h,clip,max_eq_left h, min_eq_right hH, max_eq_left (h.trans hH),
      min_eq_right hT,he]
    ring
  · by_cases hm : v ≤ H
    · simp [piece,h,hm,clip,max_eq_right (le_of_not_ge h),min_eq_right hm,
        max_eq_left hm,min_eq_right hT,he]
    · simp [piece,h,hm,clip,max_eq_right (le_of_not_ge h),min_eq_left (le_of_not_ge hm),
        max_eq_right (le_of_not_ge hm),min_eq_right hv]


theorem zero_weights_le_count_integrals {ι : Type*} (S : Finset ι) (v m : ι → ℝ)
    {δ H T : ℝ} (hδ : 0 < δ) (hscale : H = 2/δ) (hH : 2 ≤ H) (hT : H ≤ T)
    (hv : ∀ i ∈ S, 0 ≤ v i ∧ v i ≤ T) (hm : ∀ i ∈ S, 0 ≤ m i)
    (U : ℝ → ℝ) (hU : ContinuousOn U (Icc 2 T))
    (hcount : ∀ t ∈ Icc 2 T, countHeight S v m t ≤ U t) :
    ∑ i ∈ S, m i*zeroHeightWeight δ (v i) ≤ exp (δ/2) * (
      (3/2)*U 2 + (∫ t in 2..H, U t*(1/t^2)) +
      (∫ t in H..T, U t*(3*H^2/t^4)) + U T*(H^2/T^3)) := by
  classical
  have pre (t : ℝ) (ht : t ∈ Icc 2 T) : belowHeight S v m t ≤ U t := by
    apply le_trans _ (hcount t ht)
    apply sum_le_sum
    intro i hi
    by_cases h : v i < t
    · simp [h,h.le]
    · by_cases he : v i ≤ t <;> simp [h,he,hm i hi]
  have hH0 : 0 < H := by linarith
  have hT0 : 0 < T := by linarith
  have hc1 : ContinuousOn (fun t:ℝ => 1/t^2) (Icc 2 H) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    fun_prop (disch := positivity)
  have hc3 : ContinuousOn (fun t:ℝ => 3*H^2/t^4) (Icc H T) := by
    intro t ht
    have ht0 : 0 < t := hH0.trans_le ht.1
    fun_prop (disch := positivity)
  have hleft : Icc (2:ℝ) H ⊆ Icc 2 T := Icc_subset_Icc_right hT
  have hright : Icc H T ⊆ Icc 2 T := Icc_subset_Icc_left hH
  have hl := layer_bound S v m hH
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hH).2 hc1.integrableOn_Icc)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hH).2 ((hU.mono hleft).mul hc1).integrableOn_Icc)
    (fun t _ => by positivity) (fun t ht => pre t (hleft ht))
    (F:=fun t=>1/t) (fun z hz => inv_layer (by linarith [hz.1]) hz.2)
  have hr := layer_bound S v m hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hc3.integrableOn_Icc)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 ((hU.mono hright).mul hc3).integrableOn_Icc)
    (fun t _ => by positivity) (fun t ht => pre t (hright ht))
    (F:=fun t=>H^2/t^3) (fun z hz => cube_layer (hH0.trans_le hz.1) hz.2)
  have hj := hcount 2 ⟨le_rfl,hH.trans hT⟩
  have hmass := hcount T ⟨hH.trans hT,le_rfl⟩
  have heqm : countHeight S v m T = ∑ i ∈ S, m i := by
    apply sum_congr rfl
    intro i hi
    simp [(hv i hi).2]
  rw [heqm] at hmass
  have hjump : (∑ i ∈ S, m i * (if v i ≤ 2 then 3/2 else 0)) = countHeight S v m 2 * (3/2) := by
    rw [countHeight,sum_mul]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hs : (∑ i ∈ S, m i*piece H (v i)) ≤ _ :=
    calc
      _ = _ := sum_congr rfl fun i hi => congrArg (m i * ·) (piece_layers hH hT (hv i hi).2)
      _ ≤ (3/2)*U 2 + (∫ t in 2..H, U t*(1/t^2)) +
          (∫ t in H..T, U t*(3*H^2/t^4)) + U T*(H^2/T^3) := by
        simp only [mul_add, sum_add_distrib, hjump, ← sum_mul]
        linarith [mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ H^2/T^3)]
  calc
    _ ≤ ∑ i ∈ S, m i*(exp (δ/2)*piece H (v i)) := by
      apply sum_le_sum
      intro i hi
      rw [hscale]
      exact mul_le_mul_of_nonneg_left (weight_piece hδ (hv i hi).1) (hm i hi)
    _ = exp (δ/2)* ∑ i ∈ S, m i*piece H (v i) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (exp_pos _).le


end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Real Finset DirichletCharacter

private noncomputable def offset (q : ℕ) := log (q:ℝ) - log (2*π)
private noncomputable def intercept (q : ℕ) := (7/20:ℝ)*log (q:ℝ) + 13/2

noncomputable def countEnvelope (q : ℕ) (t : ℝ) :=
  (t/π)*(offset q + log t - 1) + intercept q + (7/20:ℝ)*log t

private theorem registered_count_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (Z : Finset ℂ)
    (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0)
    {t : ℝ} (ht : 2 ≤ t) :
    countHeight Z (fun s => |s.im|) (fun s => (analyticOrderNatAt (LFunction χ) s:ℝ)) t ≤
      countEnvelope q t := by
  classical
  obtain ⟨S,hS,hB⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hχ t ht
  have hsub : Z.filter (fun s => |s.im| ≤ t) ⊆ S := by
    intro s hs
    obtain ⟨hz,hi⟩ := mem_filter.mp hs
    obtain ⟨h0,h1,hw⟩ := hZ s hz
    exact (hS s).2 ⟨h0,h1,hi,hw⟩
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ht0 : 0 < t := by linarith
  have hb := (abs_le.mp hB).2
  rw [log_div (by positivity) (by positivity), log_mul hq.ne' ht0.ne',
    log_mul (by positivity : (2*π:ℝ) ≠ 0) (exp_pos (1:ℝ)).ne', log_exp] at hb
  unfold countHeight
  rw [← sum_filter]
  calc
    _ ≤ ∑ s ∈ S, (analyticOrderNatAt (LFunction χ) s:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ countEnvelope q t := by
      rw [← Nat.cast_sum]
      unfold countEnvelope offset intercept
      linarith

private noncomputable def firstPrimitive (q : ℕ) (t : ℝ) :=
  ((offset q-1)*log t + (log t)^2/2)/π - (intercept q + (7/20:ℝ)*(log t+1))/t

private noncomputable def lastPrimitive (q : ℕ) (H t : ℝ) :=
  -H^2*((3/(2*π))*((offset q+log t-1/2)/t^2) +
    (intercept q + (7/20:ℝ)*(log t+1/3))/t^3)

private theorem first_deriv (q : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (firstPrimitive q) (countEnvelope q t*(1/t^2)) t := by
  unfold firstPrimitive countEnvelope
  have hl := hasDerivAt_log ht.ne'
  have h1 := ((hl.const_mul (offset q-1)).add ((hl.pow 2).div_const 2)).div_const π
  have h2 := (((hl.add_const 1).const_mul (7/20:ℝ)).const_add (intercept q)).div
    (hasDerivAt_id' t) ht.ne'
  convert h1.sub h2 using 1
  field_simp
  ring

private theorem last_deriv (q : ℕ) (H : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lastPrimitive q H) (countEnvelope q t*(3*H^2/t^4)) t := by
  unfold lastPrimitive countEnvelope
  have hl := hasDerivAt_log ht.ne'
  have h1 := (((hl.const_add (offset q)).sub_const (1/2)).div
    (hasDerivAt_pow 2 t) (by positivity)).const_mul (3/(2*π))
  have h2 := (((hl.add_const (1/3)).const_mul (7/20:ℝ)).const_add (intercept q)).div
    (hasDerivAt_pow 3 t) (by positivity)
  convert (h1.add h2).const_mul (-H^2) using 1
  field_simp
  ring


noncomputable def integratedCount (q : ℕ) (H : ℝ) :=
  (3/2)*countEnvelope q 2 + firstPrimitive q H - firstPrimitive q 2 - lastPrimitive q H H

theorem primitive_weighted_count_closed {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 2 ≤ q) (hχ : χ.IsPrimitive) (Z : Finset ℂ)
    (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0)
    {δ H T : ℝ} (hδ : 0 < δ) (hscale : H = 2/δ) (hH : 4 ≤ H) (hT : H ≤ T)
    (hheight : ∀ s ∈ Z, |s.im| ≤ T) :
    ∑ s ∈ Z, (analyticOrderNatAt (LFunction χ) s:ℝ)*zeroHeightWeight δ |s.im| ≤
      exp (δ/2)*integratedCount q H := by
  have hTH : 2 ≤ H := by linarith
  have hT0 : 0 < T := by linarith
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hu : ContinuousOn (countEnvelope q) (Set.Icc 2 T) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold countEnvelope
    fun_prop (disch := positivity)
  have hw := zero_weights_le_count_integrals Z (fun s:ℂ => |s.im|)
    (fun s => (analyticOrderNatAt (LFunction χ) s:ℝ)) hδ hscale hTH hT
    (fun i hi => ⟨abs_nonneg _,hheight i hi⟩) (fun _ _ => by positivity)
    (countEnvelope q) hu (fun t ht => registered_count_bound hχ Z hZ ht.1)
  have hi : (∫ t in 2..H, countEnvelope q t*(1/t^2)) = firstPrimitive q H-firstPrimitive q 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hTH] at ht
      exact first_deriv _ (by linarith [ht.1])
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hTH] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      unfold countEnvelope
      fun_prop (disch := positivity)
  have hj : (∫ t in H..T, countEnvelope q t*(3*H^2/t^4)) = lastPrimitive q H T-lastPrimitive q H H := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact last_deriv _ _ (by linarith [ht.1])
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      unfold countEnvelope
      fun_prop (disch := positivity)
  rw [hi,hj] at hw
  have hQT : 2*π ≤ (q:ℝ)*T := by nlinarith [pi_lt_four, mul_nonneg (sub_nonneg.mpr hq') hT0.le]
  have hlog := log_le_log (by positivity) hQT
  rw [log_mul (by positivity) hT0.ne'] at hlog
  have ha : 0 ≤ offset q+log T+1/2 := by unfold offset; linarith
  have hcancel : lastPrimitive q H T + countEnvelope q T*(H^2/T^3) ≤ 0 := by
    have eq : lastPrimitive q H T + countEnvelope q T*(H^2/T^3) =
        -(H^2/(2*π*T^2))*(offset q + log T + 1/2) - (7/60:ℝ)*H^2/T^3 := by
      unfold lastPrimitive countEnvelope
      field_simp
      ring
    rw [eq]
    linarith [mul_nonneg (by positivity : 0 ≤ H^2/(2*π*T^2)) ha,
      (show 0 ≤ (7/60:ℝ)*H^2/T^3 by positivity)]
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold integratedCount
  linarith


theorem integratedCount_log_poly (q : ℕ) [NeZero q] {x : ℝ} (hx : 1 ≤ x) :
    integratedCount q (8*sqrt x) ≤ log x^2/(8*π) + log q*log x/(2*π) +
      (1/8:ℝ)*log x + (129/50:ℝ)*log q + 11 := by
  let H := 8*sqrt x
  let j := log 2
  let p := log π
  let k := 2*j-p
  have hx0 : 0 < x := by linarith
  have hH0 : 0 < H := by dsimp [H]; positivity
  have hlogH : log H = 3*j + log x/2 := by
    dsimp [H,j]
    rw [log_mul (by norm_num) (sqrt_pos.2 hx0).ne', log_sqrt hx0.le,
      show (8:ℝ)=2^3 by norm_num, log_pow]
    norm_num
  have hlogπ : log (2*π) = j+p := log_mul (by norm_num) pi_pos.ne'
  have jlo : 693/1000 ≤ j := by dsimp [j]; linarith [log_two_gt_d9]
  have jhi : j ≤ 694/1000 := by dsimp [j]; linarith [log_two_lt_d9]
  have hk0 : 0 ≤ k := by
    have hh := log_le_log pi_pos pi_lt_four.le
    rw [show (4:ℝ)=2^2 by norm_num, log_pow] at hh
    dsimp [k,j,p]; norm_num at hh; linarith
  have hkm : k ≤ 7/25 := by
    have hu := log_le_sub_one_of_pos (by positivity : (0:ℝ)<4/π)
    rw [log_div (by norm_num) pi_pos.ne', show (4:ℝ)=2^2 by norm_num,log_pow] at hu
    have hd : 4/π ≤ (32/25:ℝ) := by apply (div_le_iff₀ pi_pos).2; linarith [pi_gt_d4]
    norm_num at hu
    dsimp [k,p,j]; linarith
  have hpl : 11/10 ≤ p := by dsimp [k] at hkm; linarith
  have hka : (k+1/2)/(2*π) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).2; linarith [pi_gt_d4]
  have hkb : (2*j+9/2)/π + 7/10 ≤ 129/50 := by
    have h : (2*j+9/2)/π ≤ 47/25 := by apply (div_le_iff₀ pi_pos).2; linarith [pi_gt_d4]
    linarith
  have hkc : 13 + (7/10)*j - 4*(p+1)/π +
      (k^2-p^2+k+1/2)/(2*π) + 7/40 ≤ 11 := by
    have ha : (k^2-p^2+k+1/2)/(2*π) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [mul_self_le_mul_self hk0 hkm, mul_self_le_mul_self (by norm_num) hpl]
    have hb : (267/100:ℝ) ≤ 4*(p+1)/π := by
      apply (le_div_iff₀ pi_pos).2; linarith [pi_lt_d4]
    linarith
  have he : integratedCount q H =
      log x^2/(8*π) + log q*log x/(2*π) +
      ((k+1/2)/(2*π))*log x + ((2*j+9/2)/π+7/10)*log q +
      (13+(7/10)*j-4*(p+1)/π+(k^2-p^2+k+1/2)/(2*π)+7/40) - (7/30)/H := by
    unfold integratedCount countEnvelope firstPrimitive lastPrimitive offset intercept
    rw [hlogH,hlogπ]
    dsimp [k,p,j]
    field_simp
    ring
  change integratedCount q H ≤ _
  rw [he]
  have hb := log_nonneg (by exact_mod_cast NeZero.one_le : (1:ℝ) ≤ q)
  linarith [mul_le_mul_of_nonneg_right hka (log_nonneg hx),
    mul_le_mul_of_nonneg_right hkb hb, (show 0 ≤ (7/30:ℝ)/H by positivity)]

end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Finset Real DirichletCharacter

abbrev RegisteredSmoothedFormula : Prop := (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 2 ≤ q → χ.IsPrimitive → ∀ (x δ T : ℝ), 2 ≤ x → 0 < δ → δ ≤ 1 / 2 → 2 ≤ T → let Φ : ℝ → ℝ := fun w => if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2) else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2) else 0; let M : ℂ → ℂ := fun s => ((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) / ((δ : ℂ) * s)) ^ 2; ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) ∧ ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊, ((ArithmeticFunction.vonMangoldt n * Φ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)) + ∑ ρ ∈ Z, ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ * M ρ / ρ‖ ≤ 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) + 16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2

noncomputable def zeroPolynomial (L B : ℝ) :=
  L^2/(8*π) + B*L/(2*π) + (1/8:ℝ)*L + (129/50:ℝ)*B + 11

theorem primitive_twist_envelope (hformula : RegisteredSmoothedFormula) (hg : HalfPlaneGRH)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q)
    (hχ : χ.IsPrimitive) {x : ℝ} (hx : 10^6 ≤ x) :
    ‖twist x χ‖ ≤ sqrt x*((251/1000:ℝ)*log x +
      (1001/1000:ℝ)*zeroPolynomial (log x) (log q)) +
      16*(log (q:ℝ) + (3/2:ℝ)*log x + log 4 + 4)^2 := by
  let δ := 1/(4*sqrt x)
  let H := 8*sqrt x
  let P := zeroPolynomial (log x) (log q)
  have hx0 : 0 < x := by linarith
  have hs0 := sqrt_pos.2 hx0
  have hs : 1000 ≤ sqrt x := (le_sqrt (by norm_num) hx0.le).2 (by linarith)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdsmall : δ ≤ 1/4000 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hH : 4 ≤ H := by dsimp [H]; linarith
  have hscale : H = 2/δ := by dsimp [δ,H]; field_simp; ring
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hB : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hP : 0 ≤ P := by dsimp [P,zeroPolynomial]; positivity
  have hexp : exp (δ/2) ≤ 1001/1000 := by
    have hmin := Real.add_one_le_exp (-(δ/2))
    have hprod := mul_le_mul_of_nonneg_right hmin (exp_pos (δ/2)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hprod
    have := mul_le_mul_of_nonneg_right hdsmall (exp_pos (δ/2)).le
    nlinarith
  have hpoly : integratedCount q H ≤ P := integratedCount_log_poly q (by linarith)
  have hR : log ((q:ℝ)*x/δ) = log q+(3/2:ℝ)*log x + log 4 := by
    dsimp [δ]
    rw [log_div (by positivity) (by positivity), log_mul hq0.ne' hx0.ne',
      log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hs0.ne', log_sqrt hx0.le]
    ring
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := 32*sqrt x*exp (δ/2)
  let K := C*(log (q:ℝ)+7)/δ^2
  let T := max H (max 1 (K/ε))
  have hTH : H ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT0 : 0 < T := by linarith
  have hTε : K/ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htrunc : C*(log ((q:ℝ)*T)+6)/(δ^2*T^2) ≤ ε := by
    have hln : log ((q:ℝ)*T)+6 ≤ (log q+7)*T := by
      rw [log_mul hq0.ne' hT0.ne']
      nlinarith [log_le_sub_one_of_pos hT0, mul_nonneg hB (sub_nonneg.mpr hT1)]
    calc
      _ ≤ C*((log q+7)*T)/(δ^2*T^2) := by gcongr
      _ = K/T := by dsimp [K]; field_simp
      _ ≤ ε := (div_le_iff₀ hT0).2 (by linarith [(div_le_iff₀ hε).mp hTε])
  obtain ⟨Z,hZ,hF⟩ := hformula hg q χ hq hχ x δ T (by linarith) hd (by linarith) (by linarith)
  let z := ∑ s ∈ Z, ((analyticOrderNatAt (LFunction χ) s:ℕ):ℂ)*(x:ℂ)^s*mellinWeight δ s/s
  change ‖smoothedTwist x δ χ + z‖ ≤ C*(log ((q:ℝ)*T)+6)/(δ^2*T^2) +
    16*(log ((q:ℝ)*x/δ)+4)^2 at hF
  rw [hR] at hF
  have hzset (s : ℂ) (hs : s ∈ Z) : 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0 := by
    obtain ⟨h0,h1,_,hz⟩ := (hZ s).mp hs
    exact ⟨h0,h1,hz⟩
  have hz := primitive_zero_sum_le hg hχ hx0 hd Z hzset
  have hw := primitive_weighted_count_closed hq hχ Z hzset hd hscale hH hTH
    (fun s hs => ((hZ s).mp hs).2.2.1)
  have hzw : ‖z‖ ≤ sqrt x*((1001/1000)*P) :=
    hz.trans (mul_le_mul_of_nonneg_left (hw.trans
      ((mul_le_mul_of_nonneg_left hpoly (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hexp hP))) hs0.le)
  have he := unsmoothing_large_scale χ hx
  change ‖twist x χ-smoothedTwist x δ χ‖ ≤ _ at he
  have tri := norm_sub_le_norm_sub_add_norm_sub (twist x χ) (smoothedTwist x δ χ) 0
  have tri' := norm_sub_le_norm_sub_add_norm_sub (smoothedTwist x δ χ) (-z) 0
  simp only [sub_zero,sub_neg_eq_add,norm_neg] at tri tri'
  change ‖twist x χ‖ ≤ sqrt x*((251/1000)*log x + (1001/1000)*P) + _ + ε
  linarith

end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Real

noncomputable def allowance (S L B : ℝ) := S*((251/1000:ℝ)*L +
  (1001/1000:ℝ)*zeroPolynomial L B) + 16*(B+(3/2:ℝ)*L+log 4+4)^2 + (B/log 2)*L

private theorem log_four_ceiling : log 4 ≤ 7/5 := by
  rw [show (4:ℝ)=2^2 by norm_num, log_pow]; norm_num; linarith [log_two_lt_d9]

private theorem loss_le {L B : ℝ} (hL : 0 ≤ L) (hb : B ≤ L/2) : (B/log 2)*L ≤ (3/4:ℝ)*L^2 := by
  have he : 1/log 2 ≤ (3/2:ℝ) := by
    apply (div_le_iff₀ (log_pos (by norm_num))).2
    linarith [log_two_gt_d9]
  have h1 := div_le_div_of_nonneg_right hb (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h2 := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ L/2)
  have h3 : B/log 2 ≤ (3/4)*L := by
    linear_combination h1 + h2
  nlinarith [mul_le_mul_of_nonneg_right h3 hL]

theorem allowance_window {S L B : ℝ} (hs : 1000 ≤ S) (hl : 27/2 ≤ L)
    (hb : 0 ≤ B) (hd : B ≤ L/2) : allowance S L B ≤ (2/5)*S*L^2 := by
  have hL : 0 ≤ L := by linarith
  have hz : L^2/(8*π) + B*L/(2*π) ≤ (239/2000)*L^2 := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hL) (by positivity : 0 ≤ 2*π)
    have h2 : (3:ℝ)/(8*π) ≤ 239/2000 := by apply (div_le_iff₀ (by positivity)).2; linarith [pi_gt_d4]
    linear_combination h1 + mul_le_mul_of_nonneg_right h2 (sq_nonneg L)
  have hp : zeroPolynomial L B ≤ (239/2000)*L^2+(283/200)*L+11 := by
    unfold zeroPolynomial; linarith
  have hbr : B+3/2*L+log 4+4 ≤ (12/5)*L := by linarith [log_four_ceiling]
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ B+3/2*L+log 4+4) hbr
  have hrem : 16*(B+3/2*L+log 4+4)^2 + (B/log 2)*L ≤ S*((93/1000)*L^2) := by
    nlinarith [loss_le hL hd, mul_le_mul_of_nonneg_right hs (sq_nonneg L)]
  have hpoly : (251/1000)*L + (1001/1000)*zeroPolynomial L B + (93/1000)*L^2 ≤ (2/5)*L^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hL]
  unfold allowance
  linear_combination hrem + mul_le_mul_of_nonneg_left hpoly (by linarith : 0 ≤ S)

theorem allowance_endpoint {S L B : ℝ} (hs : 10^6 ≤ S) (hl : 42 ≤ L)
    (hb : 0 ≤ B) (hd : B ≤ L/3) : allowance S L B ≤ S*(3/(8*π)*L^2+(2/5)*L) := by
  have hL : 0 ≤ L := by linarith
  have hz : L^2/(8*π)+B*L/(2*π) ≤ (7/(24*π))*L^2 := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hL) (by positivity : 0 ≤ 2*π)
    linear_combination h
  have hp : zeroPolynomial L B ≤ 7/(24*π)*L^2+(197/200)*L+11 := by
    unfold zeroPolynomial; linarith
  have hbr : B+3/2*L+log 4+4 ≤ 2*L := by linarith [log_four_ceiling]
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ B+3/2*L+log 4+4) hbr
  have hrem : 16*(B+3/2*L+log 4+4)^2 + (B/log 2)*L ≤ S*((65/10^6)*L^2) := by
    nlinarith [loss_le hL (by linarith : B ≤ L/2), mul_le_mul_of_nonneg_right hs (sq_nonneg L)]
  have hgap : (2642/100000:ℝ) ≤ 3/(8*π)-(1001/1000)*(7/(24*π)) := by
    rw [show 3/(8*π)-(1001/1000)*(7/(24*π)) = 1993/(24000*π) by ring]
    apply (le_div_iff₀ (by positivity)).2; linarith [pi_lt_d4]
  have hpoly : (251/1000)*L + (1001/1000)*zeroPolynomial L B + (65/10^6)*L^2 ≤
      3/(8*π)*L^2 + (2/5)*L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hL, mul_le_mul_of_nonneg_right hgap (sq_nonneg L)]
  unfold allowance
  linear_combination hrem + mul_le_mul_of_nonneg_left hpoly (by linarith : 0 ≤ S)

end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Finset Real GoldbachResidueAbel
open ArithmeticFunction (vonMangoldt)

private theorem from_character_mean (d a : ℕ) [NeZero d] (ha : a.Coprime d)
    (I : Finset ℕ) (x B : ℝ)
    (H : ∑ χ : DirichletCharacter ℂ d, ‖(∑ n ∈ I, (vonMangoldt n : ℂ)*χ n) -
      (if χ = 1 then (x:ℂ) else 0)‖ ≤ (d.totient:ℝ)*B) :
    |(∑ n ∈ I.filter (fun n => Nat.ModEq d n a), vonMangoldt n) - x/(d.totient:ℝ)| ≤ B := by
  classical
  let A := (a:ZMod d)
  have hu : IsUnit A := (ZMod.isUnit_iff_coprime ..).mpr ha
  let coeff (χ : DirichletCharacter ℂ d) := χ A⁻¹
  let psi (χ : DirichletCharacter ℂ d) := ∑ n ∈ I, (vonMangoldt n : ℂ)*χ n
  let mean (χ : DirichletCharacter ℂ d) : ℂ := if χ = 1 then x else 0
  let ap := ∑ n ∈ I.filter (fun n => Nat.ModEq d n a), vonMangoldt n
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have orth : ∑ χ : DirichletCharacter ℂ d, coeff χ * psi χ = (d.totient:ℂ) * (ap:ℂ) := by
    simp only [psi, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [ap, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hr : ∑ χ : DirichletCharacter ℂ d, coeff χ*χ n =
        if A = (n:ZMod d) then (d.totient:ℂ) else 0 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu n
    calc
      (∑ χ : DirichletCharacter ℂ d, coeff χ*((vonMangoldt n : ℂ)*χ n)) =
          (∑ χ : DirichletCharacter ℂ d, coeff χ*χ n)*(vonMangoldt n:ℂ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ = _ := by
        rw [hr]
        by_cases ha' : Nat.ModEq d n a
        · have e : A = (n:ZMod d) := ((ZMod.natCast_eq_natCast_iff ..).mpr ha').symm
          simp [ha',e]
        · have e : A ≠ (n:ZMod d) := fun h => ha' ((ZMod.natCast_eq_natCast_iff ..).mp h.symm)
          simp [ha',e]
  have principal : ∑ χ : DirichletCharacter ℂ d, coeff χ * mean χ = (x:ℂ) := by
    simp only [mean, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hui : IsUnit A⁻¹ := by rw [← hu.unit_spec, ZMod.inv_coe_unit]; exact (hu.unit⁻¹).isUnit
    rw [show coeff 1 = 1 from MulChar.one_apply hui, one_mul]
  have eqn : ∑ χ : DirichletCharacter ℂ d, coeff χ*(psi χ-mean χ) = (d.totient:ℂ)*(ap:ℂ)-x := by
    simp only [mul_sub, Finset.sum_sub_distrib,orth,principal]
  have bound : ‖(d.totient:ℂ)*(ap:ℂ)-x‖ ≤ (d.totient:ℝ)*B := by
    rw [← eqn]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun χ _ => ?_)).trans H)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have eqreal : (d.totient:ℂ)*(ap:ℂ)-x = (((d.totient:ℝ)*(ap-x/(d.totient:ℝ)):ℝ):ℂ) := by
    push_cast; field_simp [show (d.totient:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  rw [eqreal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp] at bound
  exact (mul_le_mul_iff_right₀ hp).mp bound

private theorem progression_bound (hf : RegisteredSmoothedFormula) (hg : HalfPlaneGRH)
    {x : ℝ} {d a : ℕ} (hx : 10^6 ≤ x) (hd : 3 ≤ d) (hs : (d:ℝ) < sqrt x)
    (ha : a.Coprime d) :
    |psi d a x-x/d.totient| ≤ max (budget x d) (allowance (sqrt x) (log x) (log d)) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  let B := max (budget x d) (allowance (sqrt x) (log x) (log d))
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hB (χ : DirichletCharacter ℂ d) : ‖error x χ‖ ≤ B := by
    by_cases hone : χ = 1
    · subst χ; exact (principal_le_budget hg (by linarith) hd hs).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      let f := χ.conductor
      letI : NeZero f := ⟨χ.conductor_ne_zero⟩
      have hfn : f ≠ 1 := fun h => hone (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      have hfp : 0 < f := NeZero.pos f
      have hfd : f ≤ d := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
      have hlf : 0 ≤ log (f:ℝ) := log_nonneg (by exact_mod_cast hfp)
      have hld : log (f:ℝ) ≤ log (d:ℝ) := log_le_log (by positivity) (by exact_mod_cast hfd)
      have ht := primitive_twist_envelope hf hg (χ:=χ.primitiveCharacter) (by change 2 ≤ f; omega)
        χ.primitiveCharacter_isPrimitive hx
      change ‖twist x χ.primitiveCharacter‖ ≤ sqrt x*((251/1000)*log x +
        (1001/1000)*zeroPolynomial (log x) (log f)) + 16*(log f+3/2*log x+log 4+4)^2 at ht
      have hag (n : ℕ) (hn : n.Coprime d) :
          χ (n:ZMod d) = χ.primitiveCharacter (n:ZMod f) := by
        simpa [f] using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)).symm
      have loss := Conjectures.Goldbach.GmPrimitiveEulerLoss d f χ χ.primitiveCharacter
        χ.conductor_dvd_level hag x (by linarith)
      change ‖twist x χ-twist x χ.primitiveCharacter‖ ≤ _ at loss
      have hcard : (d.primeFactors.card:ℝ) ≤ log (d:ℝ)/log 2 :=
        (le_div_iff₀ (log_pos (by norm_num))).2 (factor_count_log (NeZero.pos d))
      have hpoly : zeroPolynomial (log x) (log f) ≤ zeroPolynomial (log x) (log d) := by
        unfold zeroPolynomial; gcongr
      have hsq : (log f+3/2*log x+log 4+4)^2 ≤ (log d+3/2*log x+log 4+4)^2 := by gcongr
      have henv : ‖twist x χ.primitiveCharacter‖ ≤ sqrt x*((251/1000)*log x +
          (1001/1000)*zeroPolynomial (log x) (log d)) + 16*(log d+3/2*log x+log 4+4)^2 := by
        apply ht.trans; gcongr
      have tri := norm_sub_le_norm_sub_add_norm_sub (twist x χ) (twist x χ.primitiveCharacter) 0
      simp only [sub_zero] at tri
      have hne : error x χ = twist x χ := by simp [error,twist,MulChar.sum_eq_zero_of_ne_one hone]
      rw [hne]; unfold allowance
      linarith [mul_le_mul_of_nonneg_right hcard hL]
  apply from_character_mean d a ha _ x B
  have center (χ : DirichletCharacter ℂ d) :
      (if χ = 1 then (x:ℂ) else 0) = (x:ℂ)/d.totient*∑ b : ZMod d, χ b := by
    by_cases h : χ = 1
    · subst χ
      rw [ite_eq_left rfl, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
        div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne')]
    · simp [h,MulChar.sum_eq_zero_of_ne_one h]
  simp only [center]
  change ∑ χ : DirichletCharacter ℂ d, ‖error x χ‖ ≤ _
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, B := sum_le_sum fun χ _ => hB χ
    _ = _ := by simp [hcard,nsmul_eq_mul]

private theorem principal_window {x : ℝ} {d : ℕ} (hL : 27/2 ≤ log x) (hd : log (d:ℝ) ≤ log x/2) :
    budget x d ≤ (2/5)*sqrt x*log x^2 := by
  have h0 : 0 ≤ log x := by linarith
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd h0) (by positivity : 0 ≤ 2*π)
  have h2 : (3:ℝ)/(8*π) ≤ 1/8 := by apply (div_le_iff₀ (by positivity)).2; linarith [pi_gt_three]
  have hc : log x^2/(8*π) + log (d:ℝ)*log x/(2*π) ≤ (1/8)*log x^2 := by
    linear_combination h1 + mul_le_mul_of_nonneg_right h2 (sq_nonneg (log x))
  unfold budget
  rw [mul_assoc (2/5:ℝ)]
  calc
    _ ≤ sqrt x*((2/5)*log x^2) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) h0]
    _ = _ := by ring

private theorem principal_endpoint {x : ℝ} {d : ℕ} (hL : 42 ≤ log x) (hd : log (d:ℝ) ≤ log x/3) :
    budget x d ≤ sqrt x*(3/(8*π)*log x^2+(2/5)*log x) := by
  have h0 : 0 ≤ log x := by linarith
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd h0) (by positivity : 0 ≤ 2*π)
  have hc : log x^2/(8*π) + log (d:ℝ)*log x/(2*π) ≤ 7/(24*π)*log x^2 := by linear_combination h1
  have hgap : (1/48:ℝ) ≤ 3/(8*π)-7/(24*π) := by
    rw [show 3/(8*π)-7/(24*π) = 1/(12*π) by ring]
    apply (le_div_iff₀ (by positivity)).2; linarith [pi_lt_four]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hgap (sq_nonneg (log x)), mul_nonneg (sub_nonneg.mpr hL) h0]

theorem cube_of_registered_smoothed_formula (hf : RegisteredSmoothedFormula) (hg : HalfPlaneGRH)
    {X x : ℝ} {d a : ℕ} (hX : 4*(10:ℝ)^18 ≤ X) (hXx : X ≤ x) (hd : 3 ≤ d)
    (hc : (d:ℝ) ≤ x^(1/3:ℝ)) (ha : a.Coprime d) :
    |countError d a x| ≤ GoldbachExplicitCoefficient.coefficient X * sqrt x * log x := by
  have hx := hX.trans hXx
  have hx0 : 0 < x := by linarith
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hb : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  let y := x^(1/3:ℝ)
  have hy0 : 0 ≤ y := rpow_nonneg hx0.le _
  have hy3 : y^3 = x := by dsimp [y]; rw [← rpow_mul_natCast hx0.le]; norm_num
  have hy : (2:ℝ)^20 ≤ y := by
    apply le_of_not_gt
    intro h
    have hh := pow_lt_pow_left₀ h hy0 (by decide : (3:ℕ) ≠ 0)
    rw [hy3] at hh; linarith
  have hlog (k : ℕ) {t : ℝ} (h : (2:ℝ)^k ≤ t) : (k:ℝ)*log 2 ≤ log t := by
    simpa only [log_pow] using log_le_log (by positivity : 0 < (2:ℝ)^k) h
  apply cube_estimate_of_two_psi_bounds hX hXx hd hc
  · intro t ht hs
    have ht2 := hy.trans ht.1
    have ht6 : 10^6 ≤ t := by linarith
    have hl0 := hlog 20 ht2
    norm_num at hl0
    have hl : 27/2 ≤ log t := by linarith [log_two_gt_d9]
    have hdb := log_le_log hdpos hs.le
    rw [log_sqrt (by linarith)] at hdb
    exact (progression_bound hf hg ht6 hd hs ha).trans <| max_le
      (principal_window hl hdb) (allowance_window ((le_sqrt (by norm_num) (by linarith)).2 (by linarith)) hl hb hdb)
  · have hx6 : 10^6 ≤ x := by linarith
    have hdb := log_le_log hdpos hc
    rw [log_rpow hx0] at hdb
    have hdL : log (d:ℝ) ≤ log x/3 := by linarith
    have hl0 := hlog 61 (show (2:ℝ)^61 ≤ x by linarith)
    norm_num at hl0
    have hl : 42 ≤ log x := by linarith [log_two_gt_d9]
    have hs : (d:ℝ) < sqrt x := hc.trans_lt (by
      rw [sqrt_eq_rpow]; apply rpow_lt_rpow_of_exponent_lt (by linarith); norm_num)
    exact (progression_bound hf hg hx6 hd hs ha).trans <| max_le
      (principal_endpoint hl hdL) (allowance_endpoint ((le_sqrt (by norm_num) hx0.le).2 (by linarith)) hl hb hdL)



end GoldbachCharacterMean

namespace GoldbachProgressionSmoothing
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

noncomputable def cutoff (δ w : ℝ) : ℝ :=
  if w ≤ -δ then 1 else if w ≤ 0 then 1-(w+δ)^2/(2*δ^2)
  else if w < δ then (δ-w)^2/(2*δ^2) else 0

noncomputable def psi (d a : ℕ) (x : ℝ) :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), vonMangoldt n

private theorem card_in_class {n N d : ℕ} (a : ℕ) (hd : 0 < d) (hn : n ≤ N) :
    (((Ioc n N).filter (fun j => Nat.ModEq d j a)).card:ℝ) ≤ ((N:ℝ)-n)/d+1 := by
  let l : ℚ := ((n:ℚ)-a)/d
  let u : ℚ := ((N:ℚ)-a)/d
  have hu : l ≤ u := by dsimp [l,u]; gcongr
  have hc := Nat.Ioc_filter_modEq_card n N hd a
  change (((Ioc n N).filter (fun j => Nat.ModEq d j a)).card:ℤ) = max (⌊u⌋-⌊l⌋) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_le_floor hu))] at hc
  have hq := congrArg (fun z : ℤ => (z:ℚ)) hc
  push_cast at hq
  have hb : (((Ioc n N).filter (fun j => Nat.ModEq d j a)).card:ℚ) ≤ u-l+1 := by
    linarith [Int.floor_le u,Int.lt_floor_add_one l]
  have eq : u-l = ((N:ℚ)-n)/d := by dsimp [u,l]; ring
  rw [eq] at hb
  have h := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at h
  exact h

noncomputable def smoothedPsi (d a : ℕ) (x δ : ℝ) :=
  ∑ n ∈ (Icc 1 ⌊exp δ*x⌋₊).filter (fun n => Nat.ModEq d n a),
    vonMangoldt n*cutoff δ (log ((n:ℝ)/x))

theorem class_unsmoothing {d : ℕ} (a : ℕ) (hd : 0 < d) {x δ : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ) :
    |psi d a x - smoothedPsi d a x δ| ≤
      ((exp δ*x-exp (-δ)*x+1)/d+1)*(log x+δ)/2 := by
  let U := exp δ*x
  let L := exp (-δ)*x
  let A := (Icc 1 ⌊U⌋₊).filter (fun n => Nat.ModEq d n a)
  let E := (Ioc ⌊L⌋₊ ⌊U⌋₊).filter (fun n => Nat.ModEq d n a)
  have hx0 : 0 < x := by linarith
  have hU : x ≤ U := le_mul_of_one_le_left hx0.le (one_le_exp_iff.2 hδ.le)
  have hL : L ≤ x := mul_le_of_le_one_left hx0.le (exp_le_one_iff.2 (by linarith))
  have hL0 : 0 ≤ L := mul_nonneg (exp_pos _).le hx0.le
  have logU : log U = log x+δ := by
    dsimp [U]; rw [log_mul (exp_pos _).ne' hx0.ne',log_exp,add_comm]
  let z (n:ℕ) : ℝ := if (n:ℝ) ≤ x then 1 else 0
  have htr : psi d a x = ∑ n ∈ A, vonMangoldt n*z n := by
    unfold psi
    calc
      _ = ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), vonMangoldt n*z n := by
        apply sum_congr rfl; intro n hn
        have hnx := (Nat.le_floor_iff hx0.le).mp (mem_Icc.mp (mem_filter.mp hn).1).2
        simp [z,hnx]
      _ = _ := by
        apply sum_subset (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_le_floor hU)))
        intro n hn habs
        have hnx : ¬ (n:ℝ) ≤ x := fun h => habs <| mem_filter.mpr
          ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,Nat.le_floor h⟩,(mem_filter.mp hn).2⟩
        simp [z,hnx]
  let v (n:ℕ) := cutoff δ (log ((n:ℝ)/x))
  have hpoint (n:ℕ) (hn : n ∈ A) :
      |vonMangoldt n*z n-vonMangoldt n*v n| ≤ if n ∈ E then (log x+δ)/2 else 0 := by
    obtain ⟨hI,hmod⟩ := mem_filter.mp hn
    obtain ⟨hn1,hnU⟩ := mem_Icc.mp hI
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv := div_pos hn0 hx0
    by_cases he : n ∈ E
    · rw [ite_eq_left he,← mul_sub,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      have hcut : log ((n:ℝ)/x) ≤ 0 ↔ (n:ℝ) ≤ x := by rw [log_nonpos_iff hdiv.le,div_le_one hx0]
      have hh : |(if log ((n:ℝ)/x) ≤ 0 then (1:ℝ) else 0)-cutoff δ (log ((n:ℝ)/x))| ≤ 1/2 := by
        unfold cutoff; split_ifs <;> norm_num <;> try linarith
        all_goals rw [abs_le]; constructor <;> field_simp <;> nlinarith
      simp only [hcut] at hh
      change |z n-v n| ≤ 1/2 at hh
      have hln := log_le_log hn0 ((Nat.le_floor_iff (hx0.le.trans hU)).mp hnU)
      rw [logU] at hln
      have h := mul_le_mul (vonMangoldt_le_log.trans hln) hh (abs_nonneg _) (by linarith [log_nonneg hx])
      linarith
    · rw [ite_eq_right he]
      have hnL : n ≤ ⌊L⌋₊ := le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hnU⟩,hmod⟩)
      have hl := (Nat.le_floor_iff hL0).mp hnL
      have hw : log ((n:ℝ)/x) ≤ -δ := (log_le_iff_le_exp hdiv).2 ((div_le_iff₀ hx0).2 hl)
      simp [z,v,cutoff,hl.trans hL,hw]
  have hEA : E ⊆ A := by
    intro n hn
    obtain ⟨hi,hm⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hm⟩
  have hN := card_in_class a hd (Nat.floor_le_floor (hL.trans hU))
  have hw : (⌊U⌋₊:ℝ)-(⌊L⌋₊:ℝ) ≤ U-L+1 := by
    linarith [Nat.floor_le (hx0.le.trans hU),Nat.lt_floor_add_one L]
  have hE : (E.card:ℝ) ≤ (U-L+1)/d+1 := hN.trans (by gcongr)
  rw [htr]
  change |(∑ n ∈ A, vonMangoldt n*z n)-(∑ n ∈ A, vonMangoldt n*v n)| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ A, |vonMangoldt n*z n-vonMangoldt n*v n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ A, (if n ∈ E then (log x+δ)/2 else 0) := sum_le_sum hpoint
    _ = (E.card:ℝ)*((log x+δ)/2) := by
      rw [← sum_filter]
      have he : A.filter (· ∈ E) = E := by ext n; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hEA h)
      simp [he]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right hE (by linarith [log_nonneg hx] : 0 ≤ (log x+δ)/2)
      dsimp [U,L] at this; linarith

/-- In the large-modulus range the smoothing width can grow with the
modulus while the edge cost stays below 0.3 √x log x. The width parameter
can be the modulus, its totient, or any smaller positive real. -/
theorem class_scaled_unsmoothing {d : ℕ} (a : ℕ) (hd : 0 < d)
    {x w : ℝ} (hx : 10^6 ≤ x) (hw : 0 < w) (hwd : w ≤ d) (hws : w ≤ sqrt x) :
    |psi d a x - smoothedPsi d a x (w/(4*sqrt x))| ≤ (3/10:ℝ)*sqrt x*log x := by
  let δ := w/(4*sqrt x)
  have hx0 : 0 ≤ x := by linarith
  have hs : 1000 ≤ sqrt x := (le_sqrt (by norm_num) hx0).2 (by linarith)
  have hs0 : 0 < sqrt x := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/4 := by
    dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  have lo : 1-δ ≤ exp (-δ) := by linarith [add_one_le_exp (-δ)]
  have hp := mul_le_mul_of_nonneg_right lo (exp_pos δ).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hp
  have he : exp δ ≤ 4/3 := by nlinarith [mul_le_mul_of_nonneg_right hδ' (exp_pos δ).le]
  have hi : exp δ ≤ 1+(4/3)*δ := by nlinarith [mul_le_mul_of_nonneg_right he hδ.le]
  have hwidth := mul_le_mul_of_nonneg_right (sub_le_sub hi lo) hx0
  have hδx : δ*x = w*sqrt x/4 := by
    dsimp [δ]; rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [sq_sqrt hx0, congrArg (fun z : ℝ => 4*w*z) (sq_sqrt hx0)]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hedge : (exp δ*x-exp (-δ)*x+1)/d ≤ (7/12)*sqrt x+1 := by
    apply (div_le_iff₀ hd0).2
    nlinarith [mul_le_mul_of_nonneg_right hwd hs0.le]
  have hc : (exp δ*x-exp (-δ)*x+1)/d+1 ≤ (293/500)*sqrt x := by linarith
  have hlog : 25/2 ≤ log x := by
    have hl := log_le_log (by norm_num : (0:ℝ)<2^19) (by linarith : (2:ℝ)^19 ≤ x)
    rw [log_pow] at hl
    norm_num at hl
    linarith [log_two_gt_d9]
  have hl : log x+δ ≤ (51/50)*log x := by linarith
  have h := mul_le_mul hc hl (by linarith) (by positivity)
  apply (class_unsmoothing a hd (by linarith : 1 ≤ x) hδ).trans
  nlinarith [mul_nonneg hs0.le (by linarith : 0 ≤ log x)]

end GoldbachProgressionSmoothing

namespace GoldbachCharacterMean
open Finset Real DirichletCharacter

theorem primitive_smoothed_bound (hg : HalfPlaneGRH)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q)
    (hχ : χ.IsPrimitive) {x δ : ℝ} (hx : 2 ≤ x) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ‖smoothedTwist x δ χ‖ ≤ sqrt x * (exp (δ/2) * integratedCount q (2/δ)) +
      16*(log ((q:ℝ)*x/δ)+4)^2 := by
  let H := 2/δ
  have hH : 4 ≤ H := (le_div_iff₀ hd).2 (by linarith)
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hB : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := 32*sqrt x*exp (δ/2)
  let K := C*(log (q:ℝ)+7)/δ^2
  let T := max H (max 1 (K/ε))
  have hTH : H ≤ T := le_max_left _ _
  have hT1 : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT0 : 0 < T := by linarith
  have hTε : K/ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htrunc : C*(log ((q:ℝ)*T)+6)/(δ^2*T^2) ≤ ε := by
    have hln : log ((q:ℝ)*T)+6 ≤ (log q+7)*T := by
      rw [log_mul hq0.ne' hT0.ne']
      nlinarith [log_le_sub_one_of_pos hT0, mul_nonneg hB (sub_nonneg.mpr hT1)]
    calc
      _ ≤ C*((log q+7)*T)/(δ^2*T^2) := by gcongr
      _ = K/T := by dsimp [K]; field_simp
      _ ≤ ε := (div_le_iff₀ hT0).2 (by linarith [(div_le_iff₀ hε).mp hTε])
  have hf : RegisteredSmoothedFormula := Conjectures.Goldbach.GmSmoothedExplicitFormula
  obtain ⟨Z,hZ,hF⟩ := hf hg q χ hq hχ x δ T hx hd hd' (by linarith)
  let z := ∑ s ∈ Z, ((analyticOrderNatAt (LFunction χ) s:ℕ):ℂ)*(x:ℂ)^s*mellinWeight δ s/s
  change ‖smoothedTwist x δ χ+z‖ ≤ C*(log ((q:ℝ)*T)+6)/(δ^2*T^2) + _ at hF
  have hzeros (s : ℂ) (hs : s ∈ Z) : 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0 := by
    obtain ⟨h0,h1,_,hz⟩ := (hZ s).mp hs
    exact ⟨h0,h1,hz⟩
  have hw := primitive_weighted_count_closed hq hχ Z hzeros hd (show H = 2/δ from rfl)
    hH hTH (fun s hs => ((hZ s).mp hs).2.2.1)
  have hz : ‖z‖ ≤ sqrt x * (exp (δ/2)*integratedCount q H) :=
    (primitive_zero_sum_le hg hχ hx0 hd Z hzeros).trans
      (mul_le_mul_of_nonneg_left hw (sqrt_nonneg x))
  have ht := norm_sub_le_norm_sub_add_norm_sub (smoothedTwist x δ χ) (-z) 0
  simp only [sub_zero,sub_neg_eq_add,norm_neg] at ht
  change ‖smoothedTwist x δ χ‖ ≤ sqrt x*(exp (δ/2)*integratedCount q H) + _ + ε
  linarith

theorem primitive_smoothed_scaled (hg : HalfPlaneGRH)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    {x w : ℝ} (hx : 2 ≤ x) (hw : 0 < w) (hws : w ≤ sqrt x) :
    let δ := w/(4*sqrt x)
    ‖smoothedTwist x δ χ‖ ≤ sqrt x*(exp (δ/2)*zeroPolynomial (log x-2*log w) (log q)) +
      16*(log ((q:ℝ)*x/δ)+4)^2 := by
  let δ := w/(4*sqrt x)
  have hx0 : 0 < x := by linarith
  have hs0 := sqrt_pos.2 hx0
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1/2 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hr : 1 ≤ sqrt x/w := (one_le_div hw).2 hws
  have hr0 : 0 ≤ sqrt x/w := by positivity
  have hy : 1 ≤ (sqrt x/w)^2 := by nlinarith
  have h := integratedCount_log_poly q hy
  rw [sqrt_sq hr0,log_pow,log_div hs0.ne' hw.ne',log_sqrt hx0.le] at h
  have ht : 2/δ = 8*(sqrt x/w) := by dsimp [δ]; field_simp; ring
  have hp : integratedCount q (2/δ) ≤ zeroPolynomial (log x-2*log w) (log q) := by
    rw [ht]; unfold zeroPolynomial
    convert h using 1 <;> push_cast <;> ring
  exact (primitive_smoothed_bound hg hq hχ hx hd hd').trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (exp_pos (δ/2)).le) (sqrt_nonneg x)) le_rfl)

end GoldbachCharacterMean

namespace GoldbachWeightedConductor
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

noncomputable def weightedTwist {d : ℕ} (χ : DirichletCharacter ℂ d)
    (b : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, ((vonMangoldt n * b n : ℝ):ℂ) * χ (n : ZMod d)

private theorem zero_at_nonunit {d n : ℕ} (χ : DirichletCharacter ℂ d) (hn : ¬ n.Coprime d) :
    χ (n : ZMod d) = 0 := by
  simpa using (χ.apply_eq_zero_iff (n:ℤ)).2 (fun h => hn (Nat.isCoprime_iff_coprime.mp h))

theorem weighted_quotient_loss {d f k : ℕ} (χ : DirichletCharacter ℂ d)
    (ξ : DirichletCharacter ℂ f) (hfactor : d = f*k) (hk : 1 ≤ k)
    (hagrees : ∀ n : ℕ, n.Coprime d → χ (n : ZMod d) = ξ (n : ZMod f))
    {t : ℝ} (ht : 1 ≤ t) (b : ℕ → ℝ) (hb : ∀ n ∈ Icc 1 ⌊t⌋₊, |b n| ≤ 1) :
    ‖weightedTwist χ b t - weightedTwist ξ b t‖ ≤ (k.primeFactors.card:ℝ)*log t := by
  have point (n : ℕ) (hnm : n ∈ Icc 1 ⌊t⌋₊) :
      ‖((vonMangoldt n*b n:ℝ):ℂ) * (χ (n:ZMod d) - ξ (n:ZMod f))‖ ≤
        if ¬ n.Coprime k then vonMangoldt n else 0 := by
    by_cases hn : n.Coprime d
    · rw [hagrees n hn, sub_self, mul_zero, norm_zero]
      split <;> simp [vonMangoldt_nonneg]
    · rw [zero_at_nonunit χ hn, zero_sub, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      by_cases hnk : n.Coprime k
      · have hnf : ¬ n.Coprime f := fun h => hn (hfactor ▸ Nat.Coprime.mul_right h hnk)
        simp [hnk,zero_at_nonunit ξ hnf]
      · simp only [hnk,not_false_eq_true,if_true]
        exact (mul_le_of_le_one_right (mul_nonneg vonMangoldt_nonneg (abs_nonneg _))
          (ξ.norm_le_one _)).trans (mul_le_of_le_one_right vonMangoldt_nonneg (hb n hnm))
  unfold weightedTwist
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans ((sum_le_sum point).trans ?_)
  rw [← sum_filter]
  have hN : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hs : ((Icc 1 ⌊t⌋₊).filter (fun n => ¬n.Coprime k)) ⊆
      ((range (⌊t⌋₊+1)).filter (fun n => ¬n.Coprime k)) := by
    intro n hn
    obtain ⟨hi,hbad⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2),hbad⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => vonMangoldt_nonneg)).trans
  apply (Conjectures.Goldbach.FiniteFixedNonunitMangoldt k ⌊t⌋₊ hk hN).trans
  exact mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast (show 0 < ⌊t⌋₊ by omega))
    (Nat.floor_le (by linarith))) (Nat.cast_nonneg _)

private theorem abs_cutoff_le_one {δ : ℝ} (hd : 0 < δ) (u : ℝ) :
    |GoldbachProgressionSmoothing.cutoff δ u| ≤ 1 := by
  unfold GoldbachProgressionSmoothing.cutoff
  split_ifs with hlo hmid hhi
  · norm_num
  · rw [abs_le]
    have h := mul_self_le_mul_self (by linarith : 0 ≤ u+δ) (by linarith : u+δ ≤ δ)
    constructor <;> field_simp <;> nlinarith [sq_nonneg (u+δ)]
  · rw [abs_le]
    have h := mul_self_le_mul_self (by linarith : 0 ≤ δ-u) (by linarith : δ-u ≤ δ)
    constructor <;> field_simp <;> nlinarith [sq_nonneg (δ-u)]
  · norm_num

theorem triangular_quotient_loss {d f k : ℕ} (χ : DirichletCharacter ℂ d)
    (ξ : DirichletCharacter ℂ f) (hfactor : d = f*k) (hk : 1 ≤ k)
    (hagrees : ∀ n : ℕ, n.Coprime d → χ (n:ZMod d) = ξ (n:ZMod f))
    {x δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ) :
    let b (n : ℕ) := GoldbachProgressionSmoothing.cutoff δ (log ((n:ℝ)/x))
    ‖weightedTwist χ b (exp δ*x) - weightedTwist ξ b (exp δ*x)‖ ≤
      (k.primeFactors.card:ℝ)*(log x+δ) := by
  have hx0 : 0 < x := by linarith
  have hU : 1 ≤ exp δ*x := hx.trans (le_mul_of_one_le_left hx0.le (one_le_exp_iff.2 hd.le))
  have hlog : log (exp δ*x) = log x+δ := by rw [log_mul (exp_pos _).ne' hx0.ne',log_exp,add_comm]
  rw [← hlog]
  exact weighted_quotient_loss χ ξ hfactor hk hagrees hU _ (fun _ _ => abs_cutoff_le_one hd _)

end GoldbachWeightedConductor

namespace GoldbachCharacterMean
open Finset Real
open ArithmeticFunction (vonMangoldt)
open GoldbachWeightedConductor

theorem weighted_character_mean (d a : ℕ) [NeZero d] (ha : a.Coprime d)
    (I : Finset ℕ) (b : ℕ → ℝ) (x B : ℝ)
    (H : ∑ χ : DirichletCharacter ℂ d, ‖(∑ n ∈ I, (b n : ℂ)*χ n) -
      (if χ = 1 then (x:ℂ) else 0)‖ ≤ (d.totient:ℝ)*B) :
    |(∑ n ∈ I.filter (fun n => Nat.ModEq d n a), b n) - x/(d.totient:ℝ)| ≤ B := by
  classical
  let A := (a:ZMod d)
  have hu : IsUnit A := (ZMod.isUnit_iff_coprime ..).mpr ha
  let coeff (χ : DirichletCharacter ℂ d) := χ A⁻¹
  let psi (χ : DirichletCharacter ℂ d) := ∑ n ∈ I, (b n : ℂ)*χ n
  let mean (χ : DirichletCharacter ℂ d) : ℂ := if χ = 1 then x else 0
  let ap := ∑ n ∈ I.filter (fun n => Nat.ModEq d n a), b n
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have orth : ∑ χ : DirichletCharacter ℂ d, coeff χ * psi χ = (d.totient:ℂ) * (ap:ℂ) := by
    simp only [psi, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [ap, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hr : ∑ χ : DirichletCharacter ℂ d, coeff χ*χ n =
        if A = (n:ZMod d) then (d.totient:ℂ) else 0 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu n
    calc
      (∑ χ : DirichletCharacter ℂ d, coeff χ*((b n : ℂ)*χ n)) =
          (∑ χ : DirichletCharacter ℂ d, coeff χ*χ n)*(b n:ℂ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ = _ := by
        rw [hr]
        by_cases ha' : Nat.ModEq d n a
        · have e : A = (n:ZMod d) := ((ZMod.natCast_eq_natCast_iff ..).mpr ha').symm
          simp [ha',e]
        · have e : A ≠ (n:ZMod d) := fun h => ha' ((ZMod.natCast_eq_natCast_iff ..).mp h.symm)
          simp [ha',e]
  have principal : ∑ χ : DirichletCharacter ℂ d, coeff χ * mean χ = (x:ℂ) := by
    simp only [mean, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hui : IsUnit A⁻¹ := by rw [← hu.unit_spec, ZMod.inv_coe_unit]; exact (hu.unit⁻¹).isUnit
    rw [show coeff 1 = 1 from MulChar.one_apply hui, one_mul]
  have eqn : ∑ χ : DirichletCharacter ℂ d, coeff χ*(psi χ-mean χ) = (d.totient:ℂ)*(ap:ℂ)-x := by
    simp only [mul_sub, Finset.sum_sub_distrib,orth,principal]
  have bound : ‖(d.totient:ℂ)*(ap:ℂ)-x‖ ≤ (d.totient:ℝ)*B := by
    rw [← eqn]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun χ _ => ?_)).trans H)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have eqreal : (d.totient:ℂ)*(ap:ℂ)-x = (((d.totient:ℝ)*(ap-x/(d.totient:ℝ)):ℝ):ℂ) := by
    push_cast; field_simp [show (d.totient:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  rw [eqreal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp] at bound
  exact (mul_le_mul_iff_right₀ hp).mp bound

noncomputable def scaledNonprincipal (x w : ℝ) (d : ℕ) : ℝ :=
  let δ := w/(4*sqrt x)
  sqrt x*(exp (δ/2)*zeroPolynomial (log x-2*log w) (log d)) +
    16*(log ((d:ℝ)*x/δ)+4)^2 + (log d/log 2)*(log x+δ)

private theorem scaled_nonprincipal {d : ℕ} [NeZero d] (hg : HalfPlaneGRH)
    (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1) {x w : ℝ}
    (hx : 2 ≤ x) (hw : 0 < w) (hws : w ≤ sqrt x) :
    ‖smoothedTwist x (w/(4*sqrt x)) χ‖ ≤ scaledNonprincipal x w d := by
  let δ := w/(4*sqrt x)
  let f := χ.conductor
  letI : NeZero f := ⟨χ.conductor_ne_zero⟩
  have hf0 : 0 < f := NeZero.pos f
  have hfn : f ≠ 1 := fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have hfd : f ∣ d := χ.conductor_dvd_level
  obtain ⟨k,hk⟩ := hfd
  have hk0 : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    exact NeZero.ne d (by simpa [he] using hk)
  have hfk : f ≤ d := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hkd : k ≤ d := Nat.le_of_dvd (NeZero.pos d) ⟨f,by rw [hk,Nat.mul_comm]⟩
  have hx0 : 0 < x := by linarith
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1/2 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hlf : log (f:ℝ) ≤ log (d:ℝ) := log_le_log (by positivity) (by exact_mod_cast hfk)
  have hlog : 0 ≤ log x-2*log w := by
    have h := log_le_log hw hws; rw [log_sqrt hx0.le] at h; linarith
  have hmono : zeroPolynomial (log x-2*log w) (log f) ≤ zeroPolynomial (log x-2*log w) (log d) := by
    unfold zeroPolynomial; gcongr
  have hfx : 1 ≤ (f:ℝ)*x/δ := by
    apply (one_le_div hd).2; have hf1 : (1:ℝ) ≤ f := by exact_mod_cast hf0
    linarith [le_mul_of_one_le_left hx0.le hf1]
  have hlogmono : log ((f:ℝ)*x/δ) ≤ log ((d:ℝ)*x/δ) := by gcongr
  have hsq : (log ((f:ℝ)*x/δ)+4)^2 ≤ (log ((d:ℝ)*x/δ)+4)^2 := by
    have := log_nonneg hfx; gcongr
  have hcard : (k.primeFactors.card:ℝ) ≤ log d/log 2 := by
    apply (le_div_iff₀ (log_pos (by norm_num))).2
    exact (factor_count_log hk0).trans (log_le_log (by positivity) (by exact_mod_cast hkd))
  have hag (n : ℕ) (hn : n.Coprime d) : χ (n:ZMod d) = χ.primitiveCharacter (n:ZMod f) := by
    simpa [f] using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)).symm
  have hdiff := triangular_quotient_loss χ χ.primitiveCharacter hk hk0 hag (by linarith : 1 ≤ x) hd
  change ‖smoothedTwist x δ χ-smoothedTwist x δ χ.primitiveCharacter‖ ≤ _ at hdiff
  have hprim := primitive_smoothed_scaled hg (χ:=χ.primitiveCharacter) (by change 2 ≤ f; omega)
    χ.primitiveCharacter_isPrimitive hx hw hws
  change ‖smoothedTwist x δ χ.primitiveCharacter‖ ≤ sqrt x*(exp (δ/2)*
    zeroPolynomial (log x-2*log w) (log f))+16*(log ((f:ℝ)*x/δ)+4)^2 at hprim
  have henv : ‖smoothedTwist x δ χ.primitiveCharacter‖ ≤ sqrt x*(exp (δ/2)*
    zeroPolynomial (log x-2*log w) (log d))+16*(log ((d:ℝ)*x/δ)+4)^2 := by
    apply hprim.trans; gcongr
  have tri := norm_sub_le_norm_sub_add_norm_sub (smoothedTwist x δ χ)
    (smoothedTwist x δ χ.primitiveCharacter) 0
  simp only [sub_zero] at tri
  unfold scaledNonprincipal
  change ‖smoothedTwist x δ χ‖ ≤ sqrt x*(exp (δ/2)*zeroPolynomial (log x-2*log w) (log d)) +
    16*(log ((d:ℝ)*x/δ)+4)^2 + (log d/log 2)*(log x+δ)
  linarith [mul_le_mul_of_nonneg_right hcard (add_nonneg (log_nonneg (by linarith : 1 ≤ x)) hd.le)]

noncomputable def scaledPrincipal (x w : ℝ) (d : ℕ) : ℝ :=
  let δ := w/(4*sqrt x)
  budget x d + (exp δ*x-exp (-δ)*x+1)*(log x+δ)/2

/-- An explicit GRH bound for a reduced class, normalized by the actual
number of characters. Only the principal character pays its full edge cost. -/
theorem scaled_progression_bound (hg : HalfPlaneGRH) {d a : ℕ} (hd : 3 ≤ d) (ha : a.Coprime d)
    {x w : ℝ} (hx : 10^6 ≤ x) (hs : (d:ℝ) < sqrt x)
    (hw : 0 < w) (hwd : w ≤ d) :
    |GoldbachProgressionSmoothing.psi d a x-x/d.totient| ≤
      (3/10:ℝ)*sqrt x*log x +
      (scaledPrincipal x w d + ((d.totient:ℝ)-1)*scaledNonprincipal x w d)/d.totient := by
  classical
  letI : NeZero d := ⟨by omega⟩
  let δ := w/(4*sqrt x)
  let P := scaledPrincipal x w d
  let B := scaledNonprincipal x w d
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hws : w ≤ sqrt x := hwd.trans hs.le
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have h1 := principal_le_budget hg (by linarith : 100 ≤ x) hd hs
  unfold error at h1
  rw [MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,div_mul_cancel₀ _
    (show (d.totient:ℂ) ≠ 0 by exact_mod_cast hp.ne')] at h1
  change ‖twist x (1 : DirichletCharacter ℂ d)-(x:ℂ)‖ ≤ _ at h1
  have hed := unsmoothing_edge_bound (1 : DirichletCharacter ℂ d) (by linarith : 1 ≤ x) hδ
  have hprincipal : ‖smoothedTwist x δ (1 : DirichletCharacter ℂ d)-(x:ℂ)‖ ≤ P := by
    have h := norm_sub_le_norm_sub_add_norm_sub (smoothedTwist x δ (1 : DirichletCharacter ℂ d))
      (twist x (1 : DirichletCharacter ℂ d)) x
    rw [norm_sub_rev (smoothedTwist ..) (twist ..)] at h
    dsimp [P,scaledPrincipal,δ] at *; linarith
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  let Z := (univ : Finset (DirichletCharacter ℂ d)).erase 1
  have hZ : (Z.card:ℝ) = (d.totient:ℝ)-1 := by
    dsimp [Z]; rw [card_erase_of_mem (mem_univ _),card_univ,hcard,Nat.cast_sub (by exact_mod_cast hp)]
    norm_num
  have H : ∑ χ : DirichletCharacter ℂ d, ‖smoothedTwist x δ χ-(if χ=1 then (x:ℂ) else 0)‖ ≤
      (d.totient:ℝ)*((P+((d.totient:ℝ)-1)*B)/d.totient) := by
    rw [mul_div_cancel₀ _ hp.ne', ← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ d))]
    simp only [ite_true]
    have hn : (∑ χ ∈ Z, ‖smoothedTwist x δ χ-(if χ=1 then (x:ℂ) else 0)‖) ≤ ∑ _χ ∈ Z, B := by
      apply sum_le_sum; intro χ hχ; have hne := (mem_erase.mp hχ).1
      rw [ite_eq_right hne,sub_zero]; exact scaled_nonprincipal hg χ hne (by linarith) hw hws
    simp only [sum_const,nsmul_eq_mul,hZ] at hn
    linarith
  have hap := weighted_character_mean d a ha (Icc 1 ⌊exp δ*x⌋₊)
    (fun n => vonMangoldt n*cutoff δ (log ((n:ℝ)/x))) x _ H
  change |GoldbachProgressionSmoothing.smoothedPsi d a x δ-x/d.totient| ≤ _ at hap
  have hu := GoldbachProgressionSmoothing.class_scaled_unsmoothing a (by omega : 0 < d) hx hw hwd hws
  exact (abs_sub_le _ (GoldbachProgressionSmoothing.smoothedPsi d a x δ) _).trans (add_le_add hu hap)

end GoldbachCharacterMean

namespace GoldbachCharacterMean
open Real

set_option maxHeartbeats 700000 in
private theorem complementary_budget {x w : ℝ} {d : ℕ}
    (hx : 4*(10:ℝ)^18 ≤ x) (hw : w = exp (log x/6))
    (hbig : x^(1/3:ℝ) ≤ d) (hs : (d:ℝ) ≤ sqrt x) :
    (3/10:ℝ)*sqrt x*log x +
      (scaledPrincipal x w d + ((d.totient:ℝ)-1)*scaledNonprincipal x w d)/d.totient ≤
      sqrt x*(3/(8*π)*log x^2+(2/5:ℝ)*log x) := by
  let L := log x
  let S := sqrt x
  let B := log (d:ℝ)
  let F : ℝ := d.totient
  let δ := w/(4*S)
  have hx0 : 0 < x := by linarith
  have hS0 : 0 < S := sqrt_pos.2 hx0
  have hS : (10:ℝ)^6 ≤ S := (le_sqrt (by norm_num) hx0.le).2 (by linarith)
  have hS2 : S^2 = x := sq_sqrt hx0.le
  have hL : 42 ≤ L := by
    have h := log_le_log (by norm_num : (0:ℝ)<2^61) (by linarith : (2:ℝ)^61 ≤ x)
    rw [log_pow] at h; norm_num at h; dsimp [L]; linarith [log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hw0 : 0 < w := hw.symm ▸ exp_pos _
  have hlogw : log w = L/6 := by rw [hw,log_exp]
  have hw3 : w^3 = S := by
    rw [hw,← exp_nat_mul]; dsimp [S]; rw [sqrt_eq_rpow,rpow_def_of_pos hx0]; congr 1; ring
  have hw2 : w^2 ≤ (d:ℝ) := by
    apply le_trans _ hbig; rw [hw,← exp_nat_mul,rpow_def_of_pos hx0]; push_cast; ring_nf; rfl
  have hwbase : 100 ≤ w := by
    by_contra! hh
    have h := pow_lt_pow_left₀ hh hw0.le (by decide : (3:ℕ) ≠ 0)
    rw [hw3] at h; linarith
  have hd0 : 0 < d := by exact_mod_cast (by nlinarith : (0:ℝ) < d)
  have hB0 : 0 ≤ B := log_nonneg (by exact_mod_cast hd0)
  have hB : B ≤ L/2 := (log_le_log (by exact_mod_cast hd0) hs).trans_eq (log_sqrt hx0.le)
  have hF0 : 0 < F := by dsimp [F]; exact_mod_cast Nat.totient_pos.mpr hd0
  have hF : w ≤ F := by
    have he := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ L/6)
    have hg : 1+(3/2)*B ≤ w := by
      change w = exp (L/6) at hw
      rw [← hw] at he
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0]
    have ht := LargeModulusAP.totient_lower d hd0
    change (d:ℝ) ≤ F*(1+(3/2)*B) at ht
    have := (mul_le_mul_of_nonneg_left hg hF0.le)
    by_contra! h
    nlinarith only [hw2.trans (ht.trans this),mul_pos hw0 (sub_pos.mpr h)]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/4000 := by
    dsimp [δ]; apply (div_le_iff₀ (by positivity)).2
    rw [← hw3]; nlinarith [mul_nonneg (show 0 ≤ w^2-1000 by nlinarith) hw0.le]
  have hp (a : ℝ) (ha : a ≤ 1/4000) : exp a ≤ 1001/1000 := by
    have hlo : 1-a ≤ exp (-a) := by linarith [add_one_le_exp (-a)]
    have h := mul_le_mul_of_nonneg_right hlo (exp_pos a).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    nlinarith [mul_le_mul_of_nonneg_right ha (exp_pos a).le]
  have he := hp δ hδ'
  have he2 := hp (δ/2) (by linarith)
  have hlo : 1-δ ≤ exp (-δ) := by linarith [add_one_le_exp (-δ)]
  have hprod := mul_le_mul_of_nonneg_right hlo (exp_pos δ).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hprod
  have hhi : exp δ ≤ 1+(1001/1000)*δ := by nlinarith [mul_le_mul_of_nonneg_right he hδ.le]
  have hδx : δ*x = w*S/4 := by
    dsimp [δ]; rw [← hS2]; field_simp
  have hwidth := mul_le_mul_of_nonneg_right (sub_le_sub hhi hlo) hx0.le
  have hedge : exp δ*x-exp (-δ)*x+1 ≤ (501/1000)*S*F := by
    have hm := mul_le_mul_of_nonneg_left hF hS0.le
    have hwS : 10000 ≤ w*S := by nlinarith [mul_le_mul_of_nonneg_right hwbase hS0.le]
    nlinarith
  have hlog' : L+δ ≤ (1001/1000)*L := by linarith
  have hcost : (exp δ*x-exp (-δ)*x+1)*(L+δ)/2 ≤ F*((26/100:ℝ)*S*L) := by
    have hh := mul_le_mul hedge hlog' (by linarith) (by positivity)
    nlinarith only [hh,mul_nonneg (mul_nonneg hS0.le hF0.le) hL0]
  have hquad : L^2/(8*π)+B*L/(2*π) ≤ (1/8:ℝ)*L^2 := by
    have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hL0) (by positivity : 0 ≤ 2*π)
    have hc : 3/(8*π) ≤ (1/8:ℝ) := by apply (div_le_iff₀ (by positivity)).2; linarith [pi_gt_three]
    linear_combination ha + mul_le_mul_of_nonneg_right hc (sq_nonneg L)
  have hb : budget x d ≤ S*((1/8:ℝ)*L^2+L) := by
    change S*(L^2/(8*π)+B*L/(2*π)+(3/4)*L+(1/2)*B) ≤ _
    apply mul_le_mul_of_nonneg_left _ hS0.le
    linarith only [hquad,hB]
  have hsmall : (1/8:ℝ)*L^2+L ≤ F*((2/1000:ℝ)*L^2) := by
    have h100 : 100 ≤ F := hwbase.trans hF
    nlinarith [mul_le_mul_of_nonneg_right h100 (sq_nonneg L),mul_nonneg (sub_nonneg.mpr hL) hL0]
  have hpr : scaledPrincipal x w d ≤ F*(S*((2/1000:ℝ)*L^2+(26/100)*L)) := by
    change budget x d + (exp δ*x-exp (-δ)*x+1)*(L+δ)/2 ≤ _
    nlinarith only [hb,hcost,mul_le_mul_of_nonneg_left hsmall hS0.le]
  have hz : (2/3*L)^2/(8*π)+B*(2/3*L)/(2*π) ≤ (71/1000:ℝ)*L^2 := by
    have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ 2/3*L))
      (by positivity : 0 ≤ 2*π)
    have hc : 2/(9*π) ≤ (71/1000:ℝ) := by apply (div_le_iff₀ (by positivity)).2; linarith [pi_gt_d4]
    linear_combination ha + mul_le_mul_of_nonneg_right hc (sq_nonneg L)
  let P := (71/1000:ℝ)*L^2+(138/100)*L+11
  have hP : zeroPolynomial (L-2*log w) B ≤ P := by
    rw [hlogw,show L-2*(L/6)=2/3*L by ring]; unfold zeroPolynomial P; linarith
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hfactor := mul_le_mul hP he2 (exp_pos _).le hP0
  have hlg : log ((d:ℝ)*x/δ) = B+3/2*L+log 4-log w := by
    dsimp [δ,B,L,S]; rw [log_div (by positivity) (by positivity),log_mul (by positivity) hx0.ne',
      log_div hw0.ne' (by positivity),log_mul (by norm_num) (sqrt_pos.2 hx0).ne',log_sqrt hx0.le]; ring
  have l4 : log 4 ≤ 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
  have lt4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hsq : (log ((d:ℝ)*x/δ)+4)^2 ≤ ((11/5:ℝ)*L)^2 := by
    rw [hlg,hlogw]; apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hk : B/log 2 ≤ L := by
    apply (div_le_iff₀ (log_pos (by norm_num))).2
    nlinarith only [hB,mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) hL0]
  have hrem : 16*(log ((d:ℝ)*x/δ)+4)^2+(B/log 2)*(L+δ) ≤ S*((1/1000:ℝ)*L^2) := by
    have := mul_le_mul hk hlog' (by linarith) hL0
    nlinarith [mul_le_mul_of_nonneg_right hS (sq_nonneg L)]
  let N := S*((73/1000:ℝ)*L^2+(139/100)*L+12)
  have hN : scaledNonprincipal x w d ≤ N := by
    change S*(exp (δ/2)*zeroPolynomial (L-2*log w) B) +16*(log ((d:ℝ)*x/δ)+4)^2+(B/log 2)*(L+δ) ≤ N
    dsimp [N]; dsimp [P] at hfactor
    nlinarith only [hrem,mul_le_mul_of_nonneg_left hfactor hS0.le,mul_nonneg hS0.le hL0,
      mul_nonneg hS0.le (sq_nonneg L),hS0.le]
  have hF1 : 0 ≤ F-1 := by linarith
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have havg : (scaledPrincipal x w d+(F-1)*scaledNonprincipal x w d)/F ≤
      S*((2/1000:ℝ)*L^2+(26/100)*L)+N := by
    apply (div_le_iff₀ hF0).2
    nlinarith only [hpr,mul_le_mul_of_nonneg_left hN hF1,hN0]
  have hc : (119/1000:ℝ) ≤ 3/(8*π) := by
    apply (le_div_iff₀ (by positivity)).2; linarith [pi_lt_d4]
  have hn : (3/10:ℝ)*L+((2/1000)*L^2+(26/100)*L)+((73/1000)*L^2+(139/100)*L+12) ≤
      3/(8*π)*L^2+(2/5)*L := by
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg L),mul_nonneg (sub_nonneg.mpr hL) hL0]
  change (3/10:ℝ)*S*L + _ ≤ S*(3/(8*π)*L^2+(2/5)*L)
  dsimp [N] at havg
  nlinarith only [havg,mul_le_mul_of_nonneg_left hn hS0.le]

theorem complementary_psi_endpoint (hg : HalfPlaneGRH) {x : ℝ} {d a : ℕ}
    (hx : 4*(10:ℝ)^18 ≤ x) (hd : 3 ≤ d) (ha : a.Coprime d)
    (hbig : x^(1/3:ℝ) ≤ d) (hs : (d:ℝ) < sqrt x) :
    |GoldbachProgressionSmoothing.psi d a x-x/d.totient| ≤ sqrt x*(3/(8*π)*log x^2+(2/5)*log x) := by
  let w := exp (log x/6)
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ log x := log_nonneg (by linarith)
  have hwd : w ≤ d := by
    apply le_trans _ hbig; rw [rpow_def_of_pos hx0]; exact exp_le_exp.2 (by linarith)
  exact (scaled_progression_bound hg hd ha (by linarith) hs (exp_pos _) hwd).trans
    (complementary_budget hx rfl hbig hs.le)

end GoldbachCharacterMean

namespace GoldbachResidueAbel
open Finset Real MeasureTheory GoldbachExplicitCoefficient
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

theorem large_modulus_linear (x : ℝ) (d a : ℕ) (hx : 100 ≤ x) (hd : sqrt x ≤ d) :
    |psi d a x-x/(d.totient:ℝ)| ≤ sqrt x*((6/5:ℝ)*log x) := by
  classical
  let y := Real.sqrt x
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := Real.sqrt_pos.mpr hx0
  have hy2 : y^2 = x := Real.sq_sqrt hx0.le
  have hy10 : 10 ≤ y := by nlinarith [sq_nonneg (y-10)]
  have hd0 : 0 < (d:ℝ) := hy.trans_le hd
  have hdN : 0 < d := by exact_mod_cast hd0
  have ly : 2 ≤ Real.log y := by
    have hb : (2:ℝ)^3 ≤ y := by norm_num; linarith
    have h := Real.log_le_log (by norm_num) hb
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hL : 2*Real.log y = Real.log x := by rw [← hy2, Real.log_pow]; norm_num
  have hlogd := Real.log_le_log hy hd
  have bound_main : x/(d.totient:ℝ) ≤ y*(1+3/4*Real.log x) := by
    let r := (d:ℝ)/y
    have hr : 1 ≤ r := (one_le_div hy).mpr hd
    have hr' : 0 < r := by linarith
    have hrid : (d:ℝ) = r*y := (div_mul_cancel₀ _ hy.ne').symm
    have hlogr : Real.log (d:ℝ) = Real.log r + Real.log y := by
      conv_lhs => rw [hrid, Real.log_mul hr'.ne' hy.ne']
    have hscale : 1+(3/2)*Real.log (d:ℝ) ≤ r*(1+(3/2)*Real.log y) := by
      have hm := mul_le_mul_of_nonneg_left (show (3:ℝ)/2 ≤ 1+(3/2)*Real.log y by linarith) (sub_nonneg.mpr hr)
      calc
        1+(3/2)*Real.log (d:ℝ) ≤ 1+(3/2)*(r-1)+(3/2)*Real.log y := by
          linarith only [hlogr,Real.log_le_sub_one_of_pos hr']
        _ ≤ _ := by nlinarith only [hm]
    have htot := LargeModulusAP.totient_lower d hdN
    have ht0 : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdN
    have h := htot.trans (mul_le_mul_of_nonneg_left hscale ht0.le)
    rw [hrid] at h
    have hcancel : y ≤ (d.totient:ℝ)*(1+(3/2)*Real.log y) := by
      apply (mul_le_mul_iff_right₀ hr').mp
      nlinarith only [h]
    rw [div_le_iff₀ ht0]
    calc
      x = y*y := by nlinarith only [hy2]
      _ ≤ y*((d.totient:ℝ)*(1+(3/2)*Real.log y)) := mul_le_mul_of_nonneg_left hcancel hy.le
      _ = _ := by rw [← hL]; ring
  let S := (Finset.Icc 1 ⌊x⌋₊).filter fun n => Nat.ModEq d n a
  have hsCard : (S.card:ℝ) ≤ y+2 := by
    let N := ⌊x⌋₊+1
    have hsub : S ⊆ (Finset.range N).filter (fun n => Nat.ModEq d n a) := by
      intro n hn
      obtain ⟨hn',hcon⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn').2),hcon⟩
    have hc := Finset.card_le_card hsub
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hdN a] at hc
    have hc' : S.card ≤ N/d+1 := hc.trans (by split_ifs <;> omega)
    have hf : (N:ℝ) ≤ x+1 := by
      dsimp [N]; push_cast; linarith [Nat.floor_le hx0.le]
    have hNd : ((N/d:ℕ):ℝ) ≤ (x+1)/(d:ℝ) := (by exact_mod_cast (Nat.div_mul_le_self N d) :
      ((N/d:ℕ):ℝ)*(d:ℝ) ≤ N) |> fun h => (le_div_iff₀ hd0).mpr (h.trans hf)
    have hcast : (S.card:ℝ) ≤ ((N/d:ℕ):ℝ)+1 := by exact_mod_cast hc'
    have hydiv : (x+1)/(d:ℝ) ≤ y+1 := by
      rw [div_le_iff₀ hd0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ y+1)]
    linarith only [hcast,hNd,hydiv]
  have sum_nonneg : 0 ≤ ∑ n ∈ S, vonMangoldt n := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have sum_le : ∑ n ∈ S, vonMangoldt n ≤ (y+2)*Real.log x := by
    calc
      _ ≤ ∑ _n ∈ S, Real.log x := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) ((by exact_mod_cast hn2 : (n:ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0.le)))
      _ = (S.card:ℝ)*Real.log x := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsCard (Real.log_nonneg (by linarith))
  change |(∑ n ∈ S, vonMangoldt n)-x/(d.totient:ℝ)| ≤ y*((6/5:ℝ)*log x)
  have hL : 4 ≤ log x := by linarith
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left (by linarith : 1+3/4*log x ≤ (6/5)*log x) hy.le
    linarith only [sum_nonneg,bound_main,h]
  · have hl : (y+2)*log x ≤ y*((6/5:ℝ)*log x) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ y-10) (by linarith : 0 ≤ log x)]
    linarith only [sum_le,hl,div_nonneg hx0.le (Nat.cast_nonneg d.totient (α:=ℝ))]

private theorem log_four_upper_complement : log 4 ≤ 2 := by
  rw [show (4:ℝ)=2^2 by norm_num, log_pow]; norm_num; linarith [log_two_lt_d9]

private theorem scale_facts_complement {x : ℝ} (hx : 4*(10:ℝ)^18 ≤ x) :
    let y := x^(1/3:ℝ)
    100 ≤ y ∧ 12 ≤ log y ∧ 36 ≤ log x ∧ 100*y ≤ sqrt x ∧ y ≤ x := by
  let y := x^(1/3:ℝ)
  change 100 ≤ y ∧ _
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := rpow_pos_of_pos hx0 _
  have hy3 : y ^ 3 = x := by
    dsimp [y]; rw [← rpow_mul_natCast hx0.le]; norm_num
  have hymin : (10:ℝ)^6 ≤ y := by
    apply le_of_not_gt
    intro hh
    have h := pow_lt_pow_left₀ hh hy0.le (by decide : (3:ℕ) ≠ 0)
    rw [hy3] at h
    linarith
  have hlog := log_le_log (by norm_num : (0:ℝ)<2^18) (show (2:ℝ)^18 ≤ y by linarith)
  rw [log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hly : 12 ≤ log y := by linarith [log_two_gt_d9]
  have hrel : log y = (1/3:ℝ)*log x := log_rpow hx0 _
  have hs : 100*y ≤ sqrt x := by
    apply (le_sqrt (by positivity) hx0.le).2
    rw [← hy3]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ y-10000 by linarith)]
  exact ⟨by linarith, hly, by linarith, hs, rpow_le_self_of_one_le (by linarith) (by norm_num)⟩


private theorem abel_remainder_complement {d a : ℕ} {y x K : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hbound : ∀ t ∈ Set.Icc y x, |thetaError d a t| ≤ K * sqrt t * log t ^ 2) :
    |∫ t in y..x, thetaError d a t / (t * log t ^ 2)| ≤ 2*K*sqrt x - 2*K*sqrt y := by
  have hlog {t : ℝ} (ht : y ≤ t) : 0 < log t := log_pos (by linarith)
  have pos {t : ℝ} (ht : t ∈ Set.uIcc y x) : 0 < t := by
    rw [Set.uIcc_of_le hyx] at ht
    linarith [ht.1]
  have hmajor : IntervalIntegrable (fun t => K / sqrt t) volume y x := by
    exact ContinuousOn.intervalIntegrable fun t ht =>
      (continuousAt_const.div continuous_sqrt.continuousAt (sqrt_pos.2 (pos ht)).ne').continuousWithinAt
  have hprimitive : (∫ t in y..x, K / sqrt t) = 2*K*sqrt x - 2*K*sqrt y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2*K*sqrt t) _ hmajor
    intro t ht
    convert (hasDerivAt_sqrt (pos ht).ne').const_mul (2*K) using 1 <;> ring
  have hint : |∫ t in y..x, thetaError d a t / (t * log t ^ 2)| ≤
      2*K*sqrt x - 2*K*sqrt y := by
    rw [← hprimitive, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hyx _ hmajor
    apply Filter.Eventually.of_forall
    intro t ht
    have hl := hlog ht.1.le
    have ht0 : 0 < t := by linarith [ht.1]
    have hs := sqrt_pos.2 ht0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht0 (sq_pos_of_pos hl))]
    calc
      _ ≤ (K * sqrt t * log t ^ 2) / (t * log t ^ 2) :=
        div_le_div_of_nonneg_right (hbound t ⟨ht.1.le,ht.2⟩) (by positivity)
      _ = K / sqrt t := by field_simp; rw [sq_sqrt ht0.le]
  exact hint

theorem count_estimate_of_uniform_psi_window {d a : ℕ} {X x : ℝ}
    (hX : 4*(10:ℝ)^18 ≤ X) (hXx : X ≤ x) (hd : 3 ≤ d)
    (hwindow : ∀ t ∈ Set.Icc (x^(1/3:ℝ)) x,
      |psi d a t - t / d.totient| ≤ (2/5:ℝ)*sqrt t*log t^2)
    (hend : |psi d a x - x / d.totient| ≤
      sqrt x * (3/(8*π)*log x^2 + (2/5:ℝ)*log x)) :
    |countError d a x| ≤ coefficient X * sqrt x * log x := by
  let y := x^(1/3:ℝ)
  obtain ⟨hy,hly,hL,hyS,hyx⟩ := scale_facts_complement (hX.trans hXx)
  change 100 ≤ y at hy
  change 12 ≤ log y at hly
  change 100*y ≤ sqrt x at hyS
  change y ≤ x at hyx
  have hd0 : 0 < d := by omega
  have hx0 : 0 < x := by linarith
  have hS := sqrt_nonneg x
  have hlx : 0 < log x := by linarith
  have window (t : ℝ) (ht : t ∈ Set.Icc y x) :
      |thetaError d a t| ≤ (1/2:ℝ)*sqrt t*log t^2 := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt := hly.trans (log_le_log (by linarith) ht.1)
    obtain ⟨hlo,hhi⟩ := thetaError_interval_of_psi d a (by linarith [ht.1] : 2 ≤ t) (hwindow t ht)
    have hratio : 4*t^(1/3:ℝ) ≤ sqrt t := by
      rw [← log_le_log_iff (by positivity) (sqrt_pos.mpr ht0),
        log_mul (by norm_num) (rpow_pos_of_pos ht0 _).ne', log_rpow ht0, log_sqrt ht0.le]
      linarith [log_four_upper_complement]
    have hsquare : log 4 + (1/2:ℝ)*log t ≤ (1/10:ℝ)*log t^2 := by
      nlinarith [log_four_upper_complement, mul_nonneg (sub_nonneg.mpr hlt) (by linarith : 0 ≤ log t)]
    have ha := mul_le_mul_of_nonneg_left hsquare (sqrt_nonneg t)
    have hb := mul_le_mul_of_nonneg_right hratio (by linarith : 0 ≤ log t)
    apply abs_le.mpr
    constructor
    · linear_combination hlo + ha + (1/2)*hb
    · nlinarith [mul_nonneg (sqrt_nonneg t) (sq_nonneg (log t))]
  have hrem := abel_remainder_complement (d:=d) (a:=a) (K:=1/2) (by linarith : 2 ≤ y) hyx window
  have hanch := elementary_anchor (a:=a) hd0 hy
  obtain ⟨hlo,hhi⟩ := thetaError_interval_of_psi d a (by linarith : 2 ≤ x) hend
  have he : |thetaError d a x / log x| ≤ sqrt x * (3/(8*π)*log x + 1/2) := by
    rw [abs_div, abs_of_pos hlx, div_le_iff₀ hlx]
    have ha := mul_le_mul_of_nonneg_left
      (show log 4 + (2/100:ℝ)*log x ≤ (1/10:ℝ)*log x by linarith [log_four_upper_complement]) hS
    have hb := mul_le_mul_of_nonneg_right hyS hlx.le
    dsimp [y] at hb
    apply abs_le.mpr
    constructor
    · linear_combination hlo + ha + (1/50)*hb
    · nlinarith [mul_nonneg hS hlx.le]
  have heq := countError_sub_eq d a (by linarith : 2 ≤ y) hyx
  have tri := abs_add_le (countError d a y) (countError d a x - countError d a y)
  rw [add_sub_cancel, heq] at tri
  have hsum := abs_add_le (thetaError d a x / log x - thetaError d a y / log y)
    (∫ t in y..x, thetaError d a t / (t * log t ^ 2))
  have hsub := abs_sub (thetaError d a x / log x) (thetaError d a y / log y)
  have hraw : |countError d a x| ≤ sqrt x * (3/(8*π)*log x + 77/50) := by
    linarith [sqrt_nonneg y]
  apply uniform_bound_of_pointwise (by linarith : 1 < X) hXx
  apply hraw.trans
  have hp : (1/4:ℝ) ≤ 1/π := by apply (le_div_iff₀ pi_pos).2; linarith [pi_lt_four]
  have hv : (6+1/π)/(4*log x)*log x = (6+1/π)/4 := by field_simp
  have h6 : 0 ≤ (6/log x^2)*log x := by positivity
  have hli := mul_nonneg (div_nonneg liTwo_nonneg (by positivity : 0 ≤ sqrt x * log x)) hlx.le
  have hcoef : 3/(8*π)*log x + 77/50 ≤ coefficient x * log x := by
    unfold coefficient
    rw [add_mul, add_mul, add_mul, hv]
    linarith
  simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_left hcoef hS


end GoldbachResidueAbel

namespace GoldbachCharacterMean
open Finset Real GoldbachResidueAbel
open ArithmeticFunction (vonMangoldt)

private theorem complement_window_psi (hf : RegisteredSmoothedFormula) (hg : HalfPlaneGRH)
    {x : ℝ} {d a : ℕ} (hx : 10^6 ≤ x) (hd : 3 ≤ d) (hs : (d:ℝ) < sqrt x)
    (ha : a.Coprime d) :
    |psi d a x-x/d.totient| ≤ max (budget x d) (allowance (sqrt x) (log x) (log d)) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  let B := max (budget x d) (allowance (sqrt x) (log x) (log d))
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hB (χ : DirichletCharacter ℂ d) : ‖error x χ‖ ≤ B := by
    by_cases hone : χ = 1
    · subst χ; exact (principal_le_budget hg (by linarith) hd hs).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      let f := χ.conductor
      letI : NeZero f := ⟨χ.conductor_ne_zero⟩
      have hfn : f ≠ 1 := fun h => hone (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      have hfp : 0 < f := NeZero.pos f
      have hfd : f ≤ d := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
      have hlf : 0 ≤ log (f:ℝ) := log_nonneg (by exact_mod_cast hfp)
      have hld : log (f:ℝ) ≤ log (d:ℝ) := log_le_log (by positivity) (by exact_mod_cast hfd)
      have ht := primitive_twist_envelope hf hg (χ:=χ.primitiveCharacter) (by change 2 ≤ f; omega)
        χ.primitiveCharacter_isPrimitive hx
      change ‖twist x χ.primitiveCharacter‖ ≤ sqrt x*((251/1000)*log x +
        (1001/1000)*zeroPolynomial (log x) (log f)) + 16*(log f+3/2*log x+log 4+4)^2 at ht
      have hag (n : ℕ) (hn : n.Coprime d) :
          χ (n:ZMod d) = χ.primitiveCharacter (n:ZMod f) := by
        simpa [f] using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)).symm
      have loss := Conjectures.Goldbach.GmPrimitiveEulerLoss d f χ χ.primitiveCharacter
        χ.conductor_dvd_level hag x (by linarith)
      change ‖twist x χ-twist x χ.primitiveCharacter‖ ≤ _ at loss
      have hcard : (d.primeFactors.card:ℝ) ≤ log (d:ℝ)/log 2 :=
        (le_div_iff₀ (log_pos (by norm_num))).2 (factor_count_log (NeZero.pos d))
      have hpoly : zeroPolynomial (log x) (log f) ≤ zeroPolynomial (log x) (log d) := by
        unfold zeroPolynomial; gcongr
      have hsq : (log f+3/2*log x+log 4+4)^2 ≤ (log d+3/2*log x+log 4+4)^2 := by gcongr
      have henv : ‖twist x χ.primitiveCharacter‖ ≤ sqrt x*((251/1000)*log x +
          (1001/1000)*zeroPolynomial (log x) (log d)) + 16*(log d+3/2*log x+log 4+4)^2 := by
        apply ht.trans; gcongr
      have tri := norm_sub_le_norm_sub_add_norm_sub (twist x χ) (twist x χ.primitiveCharacter) 0
      simp only [sub_zero] at tri
      have hne : error x χ = twist x χ := by simp [error,twist,MulChar.sum_eq_zero_of_ne_one hone]
      rw [hne]; unfold allowance
      linarith [mul_le_mul_of_nonneg_right hcard hL]
  apply weighted_character_mean d a ha _ (fun n => vonMangoldt n) x B
  have center (χ : DirichletCharacter ℂ d) :
      (if χ = 1 then (x:ℂ) else 0) = (x:ℂ)/d.totient*∑ b : ZMod d, χ b := by
    by_cases h : χ = 1
    · subst χ
      rw [ite_eq_left rfl, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
        div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)).ne')]
    · simp [h,MulChar.sum_eq_zero_of_ne_one h]
  simp only [center]
  change ∑ χ : DirichletCharacter ℂ d, ‖error x χ‖ ≤ _
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, B := sum_le_sum fun χ _ => hB χ
    _ = _ := by simp [hcard,nsmul_eq_mul]

private theorem complement_principal_window {x : ℝ} {d : ℕ} (hL : 27/2 ≤ log x) (hd : log (d:ℝ) ≤ log x/2) :
    budget x d ≤ (2/5)*sqrt x*log x^2 := by
  have h0 : 0 ≤ log x := by linarith
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd h0) (by positivity : 0 ≤ 2*π)
  have h2 : (3:ℝ)/(8*π) ≤ 1/8 := by apply (div_le_iff₀ (by positivity)).2; linarith [pi_gt_three]
  have hc : log x^2/(8*π) + log (d:ℝ)*log x/(2*π) ≤ (1/8)*log x^2 := by
    linear_combination h1 + mul_le_mul_of_nonneg_right h2 (sq_nonneg (log x))
  unfold budget
  rw [mul_assoc (2/5:ℝ)]
  calc
    _ ≤ sqrt x*((2/5)*log x^2) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) h0]
    _ = _ := by ring

theorem complementary_count_bound (hg : HalfPlaneGRH) {X x : ℝ} {d a : ℕ}
    (hX : 4*(10:ℝ)^18 ≤ X) (hXx : X ≤ x) (hd : 3 ≤ d)
    (hs : (d:ℝ) ≤ sqrt x) (hbig : x^(1/3:ℝ) < d) (ha : a.Coprime d) :
    |countError d a x| ≤ GoldbachExplicitCoefficient.coefficient X*sqrt x*log x := by
  have hx := hX.trans hXx
  have hx0 : 0 < x := by linarith
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hb : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  let y := x^(1/3:ℝ)
  have hy0 : 0 ≤ y := rpow_nonneg hx0.le _
  have hy3 : y^3 = x := by dsimp [y]; rw [← rpow_mul_natCast hx0.le]; norm_num
  have hy : (2:ℝ)^20 ≤ y := by
    apply le_of_not_gt; intro h
    have hh := pow_lt_pow_left₀ h hy0 (by decide : (3:ℕ) ≠ 0)
    rw [hy3] at hh; linarith
  apply count_estimate_of_uniform_psi_window hX hXx hd
  · intro t ht
    have ht2 := hy.trans ht.1
    have ht6 : 10^6 ≤ t := by linarith
    have hl : 27/2 ≤ log t := by
      have hh := log_le_log (by norm_num : (0:ℝ)<2^20) ht2
      rw [log_pow] at hh; norm_num at hh; linarith [log_two_gt_d9]
    by_cases hds : (d:ℝ) < sqrt t
    · have hdb := log_le_log hdpos hds.le
      rw [log_sqrt (by linarith)] at hdb
      exact (complement_window_psi Conjectures.Goldbach.GmSmoothedExplicitFormula hg ht6 hd hds ha).trans
        (max_le (complement_principal_window hl hdb)
          (allowance_window ((le_sqrt (by norm_num) (by linarith)).2 (by linarith)) hl hb hdb))
    · have h := large_modulus_linear t d a (by linarith) (le_of_not_gt hds)
      have hb' : (6/5:ℝ)*log t ≤ (2/5)*log t^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ log t)]
      apply h.trans
      nlinarith only [mul_le_mul_of_nonneg_left hb' (sqrt_nonneg t)]
  · by_cases hstrict : (d:ℝ) < sqrt x
    · exact complementary_psi_endpoint hg hx hd ha hbig.le hstrict
    · have h := large_modulus_linear x d a (by linarith) (le_of_not_gt hstrict)
      have hL : 42 ≤ log x := by
        have hh := log_le_log (by norm_num : (0:ℝ)<2^61) (by linarith : (2:ℝ)^61 ≤ x)
        rw [log_pow] at hh; norm_num at hh; linarith [log_two_gt_d9]
      have hcoef : (3/32:ℝ) ≤ 3/(8*π) := by apply (le_div_iff₀ (by positivity)).2; linarith [pi_lt_four]
      apply h.trans (mul_le_mul_of_nonneg_left _ (sqrt_nonneg _))
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0 ≤ log x),
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg (log x))]

end GoldbachCharacterMean

theorem Conjectures.Goldbach.JsLemma51Assembly : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ → let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) + 6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂); ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d → |(((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ)| ≤ c_pi * Real.sqrt x * Real.log x) := by
  intro hg
  dsimp only
  intro X hX x hXx d a hd hs ha
  by_cases hsmall : (d:ℝ) ≤ x^(1/3:ℝ)
  · simpa only [GoldbachResidueAbel.countError, GoldbachResidueAbel.count,
      GoldbachExplicitCoefficient.coefficient, GoldbachExplicitCoefficient.liTwo,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] using GoldbachCharacterMean.cube_of_registered_smoothed_formula
        Conjectures.Goldbach.GmSmoothedExplicitFormula hg hX hXx hd hsmall ha
  · simpa only [GoldbachResidueAbel.countError, GoldbachResidueAbel.count,
      GoldbachExplicitCoefficient.coefficient, GoldbachExplicitCoefficient.liTwo,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] using GoldbachCharacterMean.complementary_count_bound
        hg hX hXx hd hs (lt_of_not_ge hsmall) ha
