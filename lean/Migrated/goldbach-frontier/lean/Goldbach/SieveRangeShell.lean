import Goldbach.SieveRangeShellAuxFourier
import Goldbach.SieveRangeShellAuxArcs
import Goldbach.GeneralShell

/-! Full-grid norms and the mixed mass retained by the usable sieve-range shell. -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

namespace SieveRangeShell

private lemma log_x_le_L {X : ℕ} (hx : 0 < x X) : Real.log (x X) ≤ L X := by
  have h := Real.log_le_log hx (show x X ≤ 2 * x X by linarith only [hx])
  unfold L
  linarith only [h]

private lemma eventually_L_ge (C : ℝ) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → C ≤ L X := by
  obtain ⟨X₀, hLog⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually_ge_atTop C).natCast_atTop)
  refine ⟨max 3 X₀, le_max_left _ _, fun X hX => ?_⟩
  exact (hLog X (by omega)).trans (log_x_le_L (Nat.cast_pos.mpr (by omega)))

private lemma centered_norms (p : SRParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      gridMean (P X) (grid (P X)) (srF₀ X p) ≤ 4 * x X * L X ^ 2 := by
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let K := 4 * (Real.log 4 + 4) + 4 * C + 1
  obtain ⟨Xl, hXl, hLog⟩ := eventually_L_ge K
  obtain ⟨Xe, _, hBudget⟩ := ps_log_budget_of 36 (1 / 2) 4 (by norm_num)
  refine ⟨max Xl Xe, hXl.trans (le_max_left _ _), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := one_le_L hX1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  let R := srR₀ X p
  have hR : 1 ≤ R := SieveRangeShell.cutoff_pos hX1 p
  have hR2 : (R : ℝ) ^ 2 ≤ Real.sqrt (x X) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg R) (cutoff_le_quarter hX1 p) 2).trans_eq (by
      rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
      norm_num)
  have hW2 : weightBound R ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold weightBound; positivity) (cutoff_weight_le hX1 p) 2).trans_eq
      (by ring)
  have hbudget : 36 * L X ^ 4 ≤ Real.sqrt (x X) := by
    rw [Real.sqrt_eq_rpow]
    simpa using hBudget X (by omega)
  have hError : 4 * ((R : ℝ) * weightBound R) ^ 2 ≤ x X := calc
    _ = 4 * ((R : ℝ) ^ 2 * weightBound R ^ 2) := by rw [mul_pow]
    _ ≤ 4 * (Real.sqrt (x X) * (9 * L X ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = (36 * L X ^ 4) * Real.sqrt (x X) := by ring
    _ ≤ Real.sqrt (x X) * Real.sqrt (x X) := mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hPrime : ∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2 ≤ (Real.log 4 + 4) * (Y X : ℝ) * L X := by
    have hlog : Real.log (Y X : ℝ) ≤ L X := by rw [hY]; unfold L; linarith
    exact (Exc.sum_vM_sq_le _).trans (mul_le_mul_of_nonneg_left hlog
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); positivity))
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2 ≤
      (Y X : ℝ) * (C * L X) + 2 * ((R : ℝ) * weightBound R) ^ 2 := by
    have hG := (hSelberg R hR).trans (mul_le_mul_of_nonneg_left (cutoff_log_le hX1 p) hC.le)
    exact (modelL2Bound R (Y X) (weightBound R) hR (ps_model_weights_of R hR).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) le_rfl)
  have hErr' : x X ≤ x X * L X := le_mul_of_one_le_right hx.le hL
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖srf₀ X p n‖ ^ 2 := full_grid_parseval X _
    _ ≤ ∑ n ∈ Icc 1 (Y X), 2 * (‖vM n‖ ^ 2 + ‖model R n‖ ^ 2) := by
      refine sum_le_sum fun n hn => ?_
      simpa only [srf₀, hn, if_true, sub_eq_add_neg, norm_neg] using
        Fourier.norm_add_sq_le_two (vM n) (-model R n)
    _ = 2 * ((∑ n ∈ Icc 1 (Y X), ‖vM n‖ ^ 2) + ∑ n ∈ Icc 1 (Y X), ‖model R n‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ K * (x X * L X) := by
      rw [hY] at hPrime hModel
      dsimp only [K]
      nlinarith only [hPrime, hModel, hError, hErr']
    _ ≤ L X * (x X * L X) := mul_le_mul_of_nonneg_right (hLog X (by omega)) (mul_nonneg hx.le hL0)
    _ ≤ _ := by nlinarith only [mul_nonneg hx.le (sq_nonneg (L X))]

end SieveRangeShell

theorem sr_global_norms_of (hSigns : sr_signs) : sr_global_norms := by
  intro p
  obtain ⟨Xs, hXs, hSignsAt⟩ := hSigns p
  obtain ⟨Xn, _, hNormAt⟩ := centered_norms p
  refine ⟨max Xs Xn, hXs.trans (le_max_left _ _), fun X hX => ⟨hNormAt X (by omega), ?_⟩⟩
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hI : srI X ⊆ Icc 1 X := by
    intro n hn
    have h := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hIY : srI X ⊆ Icc 1 (Y X) :=
    hI.trans (Icc_subset_Icc_right (by unfold Y; omega))
  have hCard : ((srI X).card : ℝ) ≤ x X :=
    Nat.cast_le.mpr ((card_le_card hI).trans_eq (by simp [Nat.card_Icc]))
  calc
    _ = ∑ n ∈ Icc 1 (Y X), ‖srWC X p n‖ ^ 2 := full_grid_parseval X _
    _ = ∑ n ∈ srI X, ‖srWC X p n‖ ^ 2 :=
      (sum_subset hIY (fun n _ hn => by simp [srWC, srW, hn])).symm
    _ ≤ ∑ _n ∈ srI X, (2 * L X) ^ 2 := by
      refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [srWC, Complex.norm_real, Real.norm_eq_abs]
      exact (hSignsAt X (by omega) n).1.trans
        (mul_le_mul_of_nonneg_left (log_x_le_L hx) (by norm_num))
    _ = ((srI X).card : ℝ) * (2 * L X) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ x X * (2 * L X) ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ = _ := by ring

namespace SieveRangeShell

private lemma avg_le {X : ℕ} {E : Finset ℕ} {f' g' : ℕ → ℝ}
    (h : ∀ k ∈ E, f' k ≤ g' k) : srAvg X E f' ≤ srAvg X E g' :=
  div_le_div_of_nonneg_right (sum_le_sum h) (grid_pos X).le

private lemma avg_filter_add (X : ℕ) (E : Finset ℕ) (f' : ℕ → ℝ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    srAvg X (E.filter pred) f' + srAvg X (E.filter fun k => ¬ pred k) f' = srAvg X E f' := by
  unfold srAvg
  rw [← add_div, sum_filter_add_sum_filter_not]

private lemma mixed_nonneg (X : ℕ) (p : SRParams) (k : ℕ) : 0 ≤ srMixed X p k :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma mixed_avg_sq_le {X : ℕ} {p : SRParams} {E : Finset ℕ} (hE : E ⊆ grid (P X)) :
    srAvg X E (srMixed X p) ^ 2 ≤
      gridMean (P X) E (srF₀ X p) * gridMean (P X) (grid (P X)) (srWhat X p) := by
  let f' (k : ℕ) := ‖srF₀ X p (α_k X k)‖
  let g' (k : ℕ) := ‖srWhat X p (α_k X k)‖
  change ((∑ k ∈ E, f' k * g' k) / (P X : ℝ)) ^ 2 ≤
    ((∑ k ∈ E, f' k ^ 2) / (P X : ℝ)) * ((∑ k ∈ grid (P X), g' k ^ 2) / (P X : ℝ))
  rw [div_pow, ← mul_div_mul_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq E f' g').trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

private lemma discarded_mixed_le {X : ℕ} {p : SRParams} {E : Finset ℕ}
    (hx : 0 < x X) (hL : 0 < L X) (hE : E ⊆ grid (P X))
    (hWhat : gridMean (P X) (grid (P X)) (srWhat X p) ≤ 4 * x X * L X ^ 2)
    (hF : gridMean (P X) E (srF₀ X p) ≤ x X / (4 * 768 ^ 2 * L X ^ 2)) :
    srAvg X E (srMixed X p) ≤ x X / 768 := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := mixed_avg_sq_le hE
    _ ≤ (x X / (4 * 768 ^ 2 * L X ^ 2)) * (4 * x X * L X ^ 2) :=
      mul_le_mul hF hWhat (by unfold gridMean; positivity) (by positivity)
    _ = _ := by field_simp [hL.ne']

private lemma rpow_ratio_le {X : ℕ} {u v z : ℝ} (hX : 1 ≤ X)
    (h : u + 1 / 100 ≤ v) (hz : x X ^ v ≤ z) :
    x X ^ u / z ≤ 1 / x X ^ (1 / 100 : ℝ) := by
  have hx := one_le_x hX
  have hxpos := zero_lt_one.trans_le hx
  calc
    _ ≤ x X ^ u / x X ^ v :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (Real.rpow_pos_of_pos hxpos _) hz
    _ = x X ^ (u - v) := (Real.rpow_sub hxpos _ _).symm
    _ ≤ x X ^ (-(1 / 100) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by simp only [Real.rpow_neg hxpos.le, one_div]

private lemma low_arc_mean_le {X : ℕ} {p : SRParams} {A : Finset ℕ} (hX : 3 ≤ X)
    (hCard : x X ^ p.a ≤ m A)
    (hCount : ((srSpec X A).card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A))
    (hLow : ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → d.q ≤ srR₀ X p →
      ‖srF₀ X p α‖ ≤ x X ^ srEps p * Real.sqrt (x X * B X d)) :
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p ≤ B_k X k) (srF₀ X p) ≤
      x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hx1 := one_le_x hX1
  have hx := zero_lt_one.trans_le hx1
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let low := (srSpec X A).filter fun k => ¬ srBmin X p ≤ B_k X k
  have hPoint : ∀ k ∈ low, ‖srF₀ X p (α_k X k)‖ ^ 2 ≤
      x X * x X ^ (2 * srEps p + srNu p / 2) := by
    intro k hk
    let d := (chosenArc X k).val
    have hd : Arc (Q X) (α_k X k) d := (chosenArc X k).property hX
    have hB : B X d ≤ srBmin X p := (lt_of_not_ge (mem_filter.mp hk).2).le
    have hν : srNu p / 2 ≤ srNu p := by unfold srNu; linarith only [p.quarter_lt]
    have hq : d.q ≤ srR₀ X p := by
      apply (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr
      exact (denom_le_level X d).trans (hB.trans (Real.rpow_le_rpow_of_exponent_le hx1 hν))
    calc
      _ ≤ (x X ^ srEps p * Real.sqrt (x X * srBmin X p)) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (hLow _ d hd hq).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hx.le)) (Real.rpow_nonneg hx.le _))
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by unfold srBmin; positivity), srBmin,
          ← Real.rpow_mul_natCast hx.le, Real.rpow_add hx]
        push_cast
        ring_nf
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A) :=
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (grid_pos X).le).trans hCount
  have hRatio : x X ^ (2 * srEps p + srNu p / 2) / m A ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX1 (by
      unfold srEps srLambda srR srNu
      linarith only [p.quarter_lt, p.t_lt_a, p.a_le_third]) hCard
  calc
    _ ≤ (low.card : ℝ) / P X * (x X * x X ^ (2 * srEps p + srNu p / 2)) :=
      GeneralTargets.gridMean_le_card_mul hPoint
    _ ≤ (1 / (srEta X ^ 2 * m A)) * (x X * x X ^ (2 * srEps p + srNu p / 2)) :=
      mul_le_mul_of_nonneg_right hLowCard (by positivity)
    _ = (x X * L X ^ 10) * (x X ^ (2 * srEps p + srNu p / 2) / m A) := by
      rw [srEta]
      field_simp [hL.ne', hm.ne']
    _ ≤ (x X * L X ^ 10) * (1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := mul_one_div _ _

private lemma small_envelope_mean_le {X : ℕ} {p : SRParams} {A : Finset ℕ} (hX : 1 ≤ X)
    (hCard : x X ^ p.a ≤ m A)
    (hEnergy : srAvg X (srUpper X A (srBmin X p)) (fun k => (x X / B_k X k) ^ 2) ≤
      x X ^ (1 + srEps p) / srEta X ^ 2 * (1 / srBmin X p + 1 / m A)) :
    gridMean (P X) ((srUpper X A (srBmin X p)).filter
      fun k => ¬ 2 * srEnvelope X p k < ‖srF₀ X p (α_k X k)‖) (srF₀ X p) ≤
      8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) := by
  have hx := zero_lt_one.trans_le (one_le_x hX)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX)
  have hBmin : 0 < srBmin X p := Real.rpow_pos_of_pos hx _
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let small := (srUpper X A (srBmin X p)).filter
    fun k => ¬ 2 * srEnvelope X p k < ‖srF₀ X p (α_k X k)‖
  let scale := 4 * (x X ^ srEps p) ^ 2
  have hPoint : ∀ k ∈ small, ‖srF₀ X p (α_k X k)‖ ^ 2 ≤ scale * (x X / B_k X k) ^ 2 := by
    intro k hk
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (le_of_not_gt (mem_filter.mp hk).2) 2
    exact h.trans_eq (by unfold srEnvelope scale; ring)
  have hSw : x X ^ (3 * srEps p) / srBmin X p ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX (by
      unfold srEps srLambda srR srNu
      linarith only [p.quarter_lt, p.t_lt_a, p.a_le_third]) (le_refl _ : _ ≤ srBmin X p)
  have hAw : x X ^ (3 * srEps p) / m A ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le hX (by
      unfold srEps srLambda srR
      linarith only [p.quarter_lt, p.t_lt_a, p.a_le_third]) hCard
  calc
    _ ≤ srAvg X small (fun k => scale * (x X / B_k X k) ^ 2) := avg_le hPoint
    _ ≤ scale * srAvg X (srUpper X A (srBmin X p)) (fun k => (x X / B_k X k) ^ 2) := by
      unfold srAvg
      rw [← mul_div_assoc, mul_sum]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
        (grid_pos X).le
    _ ≤ scale * (x X ^ (1 + srEps p) / srEta X ^ 2 * (1 / srBmin X p + 1 / m A)) :=
      mul_le_mul_of_nonneg_left hEnergy (by dsimp only [scale]; positivity)
    _ = (4 * x X * L X ^ 10) *
        (x X ^ (3 * srEps p) / srBmin X p + x X ^ (3 * srEps p) / m A) := by
      have hscale : scale * x X ^ (1 + srEps p) = 4 * x X * x X ^ (3 * srEps p) := by
        dsimp only [scale]
        rw [← Real.rpow_mul_natCast hx.le, Real.rpow_add hx 1, Real.rpow_one]
        push_cast
        rw [show 4 * x X ^ (srEps p * 2) * (x X * x X ^ srEps p) =
          4 * x X * (x X ^ (srEps p * 2) * x X ^ srEps p) by ring,
          ← Real.rpow_add hx, show srEps p * 2 + srEps p = 3 * srEps p by ring]
      rw [← mul_assoc, ← mul_div_assoc, hscale, srEta]
      field_simp [hL.ne', hBmin.ne', hm.ne']
    _ ≤ (4 * x X * L X ^ 10) * (1 / x X ^ (1 / 100 : ℝ) + 1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hSw hAw) (by positivity)
    _ = _ := by ring

end SieveRangeShell

theorem sr_usable_shell_of (hSigns : sr_signs) (hGap : sr_failure_gap) (hDiv : sr_divisor_budget)
    (hSpectrum : sr_spectrum_size) (hEnergy : sr_level_energy) (hSecond : sr_second_arc) :
    sr_usable_shell := by
  intro H p
  obtain ⟨Xt, hXt, hTestAt⟩ := sr_mixed_test_of hGap H p
  obtain ⟨Xn, _, hNormAt⟩ := sr_global_norms_of hSigns p
  obtain ⟨Xl, _, hLowAt⟩ := sr_low_arc_of H p
  obtain ⟨Xs, _, hStepAt⟩ := sr_step_envelope_of hDiv hSecond p
  obtain ⟨Xe, _, hEnergyAt⟩ := hEnergy (srEps p) (eps_pos p)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge 3072
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (32 * 768 ^ 2) (1 / 100) 12 (by norm_num)
  let X₁ := max Xt (max Xn (max Xl (max Xs (max Xe (max Xg Xb)))))
  refine ⟨X₁, hXt.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hx := zero_lt_one.trans_le (one_le_x hX1)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ m A := by rw [m, hA.2]; exact Nat.le_ceil _
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  have hCount := hSpectrum X A hX3 hNonempty (targets_support hA)
  have hBmin : 1 ≤ srBmin X p :=
    Real.one_le_rpow (one_le_x hX1) (by unfold srNu; linarith only [p.quarter_lt])
  obtain ⟨hF, hWhat⟩ := hNormAt X (by omega)
  let test (k : ℕ) := srMixed X p k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : x X / 128 ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = x X * m A / 128 := by ring
      _ ≤ _ := hTestAt X (by omega) A hA
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ srMixed X p k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg X p k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p ≤ B_k X k
  let upper := srUpper X A (srBmin X p)
  let small := upper.filter fun k => ¬ 2 * srEnvelope X p k < ‖srF₀ X p (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutside : srAvg X outside test ≤ x X / 768 := by
    have hMixed : srAvg X outside (srMixed X p) ≤ 4 * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout : gridMean (P X) outside (srF₀ X p) ≤ 4 * x X * L X ^ 2 := by
        refine (div_le_div_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
            (grid_pos X).le).trans hF
      exact (mixed_avg_sq_le (filter_subset _ _)).trans
        ((mul_le_mul hFout hWhat (by unfold gridMean; positivity) (by positivity)).trans_eq (by ring))
    have hlog : 3072 ≤ L X ^ 3 := (hLogAt X (by omega)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * srMixed X p k) := by
        refine avg_le fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg X p k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside (srMixed X p) := by rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * (4 * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = 4 * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ (4 * x X) / 3072 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
      _ = _ := by ring
  have hbudget : (32 * 768 ^ 2) * L X ^ 12 ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 32 * 768 ^ 2 by norm_num)] using
      hBudget X (by omega)
  have hSmallBudget : 8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) ≤ x X / (4 * 768 ^ 2 * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = x X * ((32 * 768 ^ 2) * L X ^ 12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hx.le
  have hLowEnergy : gridMean (P X) low (srF₀ X p) ≤ x X / (4 * 768 ^ 2 * L X ^ 2) :=
    (low_arc_mean_le hX3 hCard hCount (hLowAt X (by omega))).trans
      ((div_le_div_of_nonneg_right (by
          nlinarith only [mul_nonneg hx.le (pow_nonneg hL.le 10)]) (by positivity)).trans hSmallBudget)
  have hSmallEnergy : gridMean (P X) small (srF₀ X p) ≤ x X / (4 * 768 ^ 2 * L X ^ 2) :=
    (small_envelope_mean_le hX1 hCard (hEnergyAt X (by omega) A hNonempty (targets_support hA)
      _ hBmin)).trans hSmallBudget
  have hLowLoss : srAvg X low test ≤ x X / 768 :=
    (avg_le fun k _ => hTest_le k).trans
      (discarded_mixed_le hx hL ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ x X / 768 :=
    (avg_le fun k _ => hTest_le k).trans
      (discarded_mixed_le hx hL ((filter_subset _ _).trans hUpperGrid) hWhat hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test = srAvg X (grid (P X)) test :=
    avg_filter_add X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add X _ _ (fun k => srBmin X p ≤ B_k X k)
  have hSplitUsable : srAvg X (srUsable X p A) test + srAvg X small test = srAvg X upper test :=
    avg_filter_add X _ _ (fun k => 2 * srEnvelope X p k < ‖srF₀ X p (α_k X k)‖)
  have hUsableBound := avg_le (X := X) (E := srUsable X p A) (fun k _ => hTest_le k)
  refine ⟨by linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper,
    hSplitUsable, hUsableBound], ?_⟩
  intro k hk d hd hdX
  obtain ⟨hkUpper, hSize⟩ := mem_filter.mp hk
  obtain ⟨hkSpec, hkB⟩ := mem_filter.mp hkUpper
  have hStep := hStepAt X (by omega) k (hSpecGrid hkSpec) hkB d hd hdX
  have hTriangle := norm_add_le (srF₀ X p (α_k X k) - stepError X d (α_k X k))
    (stepError X d (α_k X k))
  rw [sub_add_cancel] at hTriangle
  linarith only [hStep, hTriangle, hSize]

end
end Goldbach
