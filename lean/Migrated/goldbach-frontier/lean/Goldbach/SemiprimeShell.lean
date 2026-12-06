import Goldbach.SemiprimeNorms
import Goldbach.SieveRangeLevels
import Goldbach.GeneralShell
import Goldbach.PowerSavingRowsAuxMean

/-! Signed spectral test and mixed mass on the usable arcs. -/

namespace Goldbach.Semiprime

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

theorem mixed_test {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hA : spTargets X p A) :
    (x X / 10) * m A ≤
      srAvg X (grid (P X)) (fun k => spMixed X p k * ‖gridFourier (Aℤ A) (P X) k‖) := by
  let coeff (n : ℕ) := addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n
  let test (k : ℕ) := spWhat X p.γ (α_k X k) * spF₀ X p (α_k X k) *
    (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hFourier : ∑ k ∈ grid (P X), test k = (P X : ℂ) * ∑ n ∈ A, coeff n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, spWhat X p.γ (α_k X k) * spF₀ X p (α_k X k) *
          e (-(n : ℝ) * α_k X k) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [test, target_fourier_eq, srAhat, map_sum, Fourier.conj_e, neg_mul, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), spWhat X p.γ (α_k X k) * spF₀ X p (α_k X k) *
          e (-(n : ℝ) * α_k X k) := sum_comm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hnY := (mem_Icc.mp (hA.1 hn)).2
        have hP := PowerSavingShell.twice_Y_lt_P X
        exact sr_mixed_inversion_of (spWeightC X p.γ) (spf₀ X p) (Y X) (P X) n hP (by omega)
  obtain ⟨sign, hsign, hgap⟩ := hA.2.2
  have hCoeff : (x X / 10) * m A ≤ sign * (∑ n ∈ A, coeff n).re := by
    rw [Complex.re_sum, mul_sum]
    exact (by
      calc
        _ = ∑ _n ∈ A, x X / 10 := by simp [m, nsmul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum hgap)
  unfold srAvg
  apply (le_div_iff₀ (grid_pos X)).mpr
  calc
    _ ≤ sign * (∑ k ∈ grid (P X), test k).re := by
      rw [hFourier, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      calc
        _ ≤ (sign * (∑ n ∈ A, coeff n).re) * (P X : ℝ) :=
          mul_le_mul_of_nonneg_right hCoeff (grid_pos X).le
        _ = _ := by ring
    _ = ∑ k ∈ grid (P X), sign * (test k).re := by rw [Complex.re_sum, mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ |sign * (test k).re| := le_abs_self _
        _ = |(test k).re| := by rw [abs_mul, hsign, one_mul]
        _ ≤ _ := by
          simpa only [test, spMixed, norm_mul, Complex.norm_conj,
            mul_comm ‖spWhat X p.γ (α_k X k)‖ ‖spF₀ X p (α_k X k)‖] using Complex.abs_re_le_norm (test k)

private lemma avg_le {X : ℕ} {E : Finset ℕ} {f' g' : ℕ → ℝ}
    (h : ∀ k ∈ E, f' k ≤ g' k) : srAvg X E f' ≤ srAvg X E g' :=
  div_le_div_of_nonneg_right (sum_le_sum h) (grid_pos X).le

private lemma avg_filter_add (X : ℕ) (E : Finset ℕ) (f' : ℕ → ℝ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    srAvg X (E.filter pred) f' + srAvg X (E.filter fun k => ¬ pred k) f' = srAvg X E f' := by
  unfold srAvg
  rw [← add_div, sum_filter_add_sum_filter_not]

private lemma mixed_nonneg (X : ℕ) (p : SemiprimeParams) (k : ℕ) : 0 ≤ spMixed X p k :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma mixed_cauchy {X : ℕ} {p : SemiprimeParams} (E : Finset ℕ) :
    srAvg X E (spMixed X p) ^ 2 ≤
      gridMean (P X) E (spF₀ X p) * gridMean (P X) E (spWhat X p.γ) := by
  let f' (k : ℕ) := ‖spF₀ X p (α_k X k)‖
  let g' (k : ℕ) := ‖spWhat X p.γ (α_k X k)‖
  change ((∑ k ∈ E, f' k * g' k) / (P X : ℝ)) ^ 2 ≤
    ((∑ k ∈ E, f' k ^ 2) / (P X : ℝ)) * ((∑ k ∈ E, g' k ^ 2) / (P X : ℝ))
  rw [div_pow, ← mul_div_mul_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sum_mul_sq_le_sq_mul_sq E f' g'

private lemma mixed_avg_sq_le {X : ℕ} {p : SemiprimeParams} {E : Finset ℕ} (hE : E ⊆ grid (P X)) :
    srAvg X E (spMixed X p) ^ 2 ≤
      gridMean (P X) E (spF₀ X p) * gridMean (P X) (grid (P X)) (spWhat X p.γ) :=
  (mixed_cauchy E).trans (mul_le_mul_of_nonneg_left (Rows.gridMean_mono _ hE _)
    (Rows.gridMean_nonneg _ _ _))

private lemma discarded_mixed_le {X : ℕ} {p : SemiprimeParams} {E : Finset ℕ}
    (hx : 0 < x X) (hL : 0 < L X) (hE : E ⊆ grid (P X))
    (hWhat : gridMean (P X) (grid (P X)) (spWhat X p.γ) ≤ 4 * x X * L X ^ 2)
    (hF : gridMean (P X) E (spF₀ X p) ≤ x X / (4 * 768 ^ 2 * L X ^ 2)) :
    srAvg X E (spMixed X p) ≤ x X / 768 := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := mixed_avg_sq_le hE
    _ ≤ (x X / (4 * 768 ^ 2 * L X ^ 2)) * (4 * x X * L X ^ 2) :=
      mul_le_mul hF hWhat (by unfold gridMean; positivity) (by positivity)
    _ = _ := by field_simp [hL.ne']

private lemma rpow_ratio_le {X : ℕ} {u v z loss : ℝ} (hX : 1 ≤ X)
    (h : u + loss ≤ v) (hz : x X ^ v ≤ z) :
    x X ^ u / z ≤ 1 / x X ^ loss := by
  have hx := one_le_x hX
  have hxpos := zero_lt_one.trans_le hx
  calc
    _ ≤ x X ^ u / x X ^ v :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (Real.rpow_pos_of_pos hxpos _) hz
    _ = x X ^ (u - v) := (Real.rpow_sub hxpos _ _).symm
    _ ≤ x X ^ (-loss) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by simp only [Real.rpow_neg hxpos.le, one_div]

private lemma low_arc_mean_le {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hX : 3 ≤ X)
    (hCard : x X ^ p.a ≤ m A)
    (hCount : ((srSpec X A).card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A))
    (hLow : ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → d.q ≤ spCutoff X p →
      ‖spF₀ X p α‖ ≤ x X ^ spEps p * Real.sqrt (x X * B X d)) :
    gridMean (P X) ((srSpec X A).filter fun k => ¬ spBmin X p ≤ B_k X k) (spF₀ X p) ≤
      x X * L X ^ 10 / x X ^ spLambda p := by
  have hX1 : 1 ≤ X := by omega
  have hx1 := one_le_x hX1
  have hx := zero_lt_one.trans_le hx1
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let low := (srSpec X A).filter fun k => ¬ spBmin X p ≤ B_k X k
  have hPoint : ∀ k ∈ low, ‖spF₀ X p (α_k X k)‖ ^ 2 ≤
      x X * x X ^ (2 * spEps p + spNu p / 2) := by
    intro k hk
    let d := (chosenArc X k).val
    have hd : Arc (Q X) (α_k X k) d := (chosenArc X k).property hX
    have hB : B X d ≤ spBmin X p := (lt_of_not_ge (mem_filter.mp hk).2).le
    have hν : spNu p / 2 ≤ spNu p := by linarith only [nu_pos p]
    have hq : d.q ≤ spCutoff X p := by
      apply (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr
      exact (SieveRangeLevels.q_le_height hx.le d).trans (hB.trans (Real.rpow_le_rpow_of_exponent_le hx1 hν))
    calc
      _ ≤ (x X ^ spEps p * Real.sqrt (x X * spBmin X p)) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (hLow _ d hd hq).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hx.le)) (Real.rpow_nonneg hx.le _))
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by unfold spBmin; positivity), spBmin,
          ← Real.rpow_mul_natCast hx.le, Real.rpow_add hx]
        push_cast
        ring_nf
  have hLowCard : (low.card : ℝ) / P X ≤ 1 / (srEta X ^ 2 * m A) :=
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (grid_pos X).le).trans hCount
  have hRatio : x X ^ (2 * spEps p + spNu p / 2) / m A ≤ 1 / x X ^ spLambda p :=
    rpow_ratio_le hX1 (by
      unfold spEps
      linarith only [p.γ_lt_a, lambda_le_gamma p, (nu_bounds p).2.1, lambda_pos p]) hCard
  calc
    _ ≤ (low.card : ℝ) / P X * (x X * x X ^ (2 * spEps p + spNu p / 2)) :=
      GeneralTargets.gridMean_le_card_mul hPoint
    _ ≤ (1 / (srEta X ^ 2 * m A)) * (x X * x X ^ (2 * spEps p + spNu p / 2)) :=
      mul_le_mul_of_nonneg_right hLowCard (by positivity)
    _ = (x X * L X ^ 10) * (x X ^ (2 * spEps p + spNu p / 2) / m A) := by
      rw [srEta]
      field_simp [hL.ne', hm.ne']
    _ ≤ (x X * L X ^ 10) * (1 / x X ^ spLambda p) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := mul_one_div _ _

private lemma small_envelope_mean_le {X : ℕ} {p : SemiprimeParams} {A : Finset ℕ} (hX : 1 ≤ X)
    (hCard : x X ^ p.a ≤ m A)
    (hEnergy : srAvg X (srUpper X A (spBmin X p)) (fun k => (x X / B_k X k) ^ 2) ≤
      x X ^ (1 + spEps p) / srEta X ^ 2 * (1 / spBmin X p + 1 / m A)) :
    gridMean (P X) ((srUpper X A (spBmin X p)).filter
      fun k => ¬ 2 * spEnvelope X p k < ‖spF₀ X p (α_k X k)‖) (spF₀ X p) ≤
      8 * x X * L X ^ 10 / x X ^ spLambda p := by
  have hx := zero_lt_one.trans_le (one_le_x hX)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX)
  have hBmin : 0 < spBmin X p := Real.rpow_pos_of_pos hx _
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let small := (srUpper X A (spBmin X p)).filter
    fun k => ¬ 2 * spEnvelope X p k < ‖spF₀ X p (α_k X k)‖
  let scale := 4 * (x X ^ spEps p) ^ 2
  have hPoint : ∀ k ∈ small, ‖spF₀ X p (α_k X k)‖ ^ 2 ≤ scale * (x X / B_k X k) ^ 2 := by
    intro k hk
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (le_of_not_gt (mem_filter.mp hk).2) 2
    exact h.trans_eq (by unfold spEnvelope scale; ring)
  have hSw : x X ^ (3 * spEps p) / spBmin X p ≤ 1 / x X ^ spLambda p :=
    rpow_ratio_le hX (by
      unfold spEps
      linarith only [(nu_bounds p).1, lambda_pos p]) (le_refl _ : _ ≤ spBmin X p)
  have hAw : x X ^ (3 * spEps p) / m A ≤ 1 / x X ^ spLambda p :=
    rpow_ratio_le hX (by
      unfold spEps
      linarith only [p.γ_lt_a, lambda_le_gamma p, lambda_pos p]) hCard
  calc
    _ ≤ srAvg X small (fun k => scale * (x X / B_k X k) ^ 2) := avg_le hPoint
    _ ≤ scale * srAvg X (srUpper X A (spBmin X p)) (fun k => (x X / B_k X k) ^ 2) := by
      unfold srAvg
      rw [← mul_div_assoc, mul_sum]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
        (grid_pos X).le
    _ ≤ scale * (x X ^ (1 + spEps p) / srEta X ^ 2 * (1 / spBmin X p + 1 / m A)) :=
      mul_le_mul_of_nonneg_left hEnergy (by dsimp only [scale]; positivity)
    _ = (4 * x X * L X ^ 10) *
        (x X ^ (3 * spEps p) / spBmin X p + x X ^ (3 * spEps p) / m A) := by
      have hscale : scale * x X ^ (1 + spEps p) = 4 * x X * x X ^ (3 * spEps p) := by
        dsimp only [scale]
        rw [← Real.rpow_mul_natCast hx.le, Real.rpow_add hx 1, Real.rpow_one]
        push_cast
        rw [show 4 * x X ^ (spEps p * 2) * (x X * x X ^ spEps p) =
          4 * x X * (x X ^ (spEps p * 2) * x X ^ spEps p) by ring,
          ← Real.rpow_add hx, show spEps p * 2 + spEps p = 3 * spEps p by ring]
      rw [← mul_assoc, ← mul_div_assoc, hscale, srEta]
      field_simp [hL.ne', hBmin.ne', hm.ne']
    _ ≤ (4 * x X * L X ^ 10) * (1 / x X ^ spLambda p + 1 / x X ^ spLambda p) :=
      mul_le_mul_of_nonneg_left (add_le_add hSw hAw) (by positivity)
    _ = _ := by ring

theorem usable_shell (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ A : Finset ℕ, spTargets X p A →
      x X / 20 ≤ srAvg X (spUsable X p A) (spMixed X p) ∧
      ∀ k ∈ spUsable X p A, ∀ d : ℕ, 1 ≤ d → d ≤ X →
        ‖spF₀ X p (α_k X k)‖ ≤ 2 * ‖stepError X d (α_k X k)‖ := by
  obtain ⟨Xn, hXn, hNormAt⟩ := global_norms H p
  obtain ⟨Xl, _, hLowAt⟩ := sp_low_arc H p
  obtain ⟨Xs, _, hStepAt⟩ := sp_step_envelope p
  obtain ⟨Xe, _, hEnergyAt⟩ := sr_level_energy_of (spEps p) (eps_pos p)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge 3072
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (32 * 768 ^ 2) (spLambda p) 12 (lambda_pos p)
  let X₁ := max Xn (max Xl (max Xs (max Xe (max Xg Xb))))
  refine ⟨X₁, hXn.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  dsimp only [X₁] at hX
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hx := zero_lt_one.trans_le (one_le_x hX1)
  have hL : 0 < L X := zero_lt_one.trans_le (one_le_L hX1)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ m A := target_card_lower hA
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  have hCount := sr_spectrum_size_of X A hX3 hNonempty hA.1
  have hBmin : 1 ≤ spBmin X p :=
    Real.one_le_rpow (one_le_x hX1) (by linarith only [nu_pos p])
  obtain ⟨hF, hWhat⟩ := hNormAt X (by omega)
  let test (k : ℕ) := spMixed X p k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : x X / 10 ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = (x X / 10) * m A := by ring
      _ ≤ _ := mixed_test hA
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ spMixed X p k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg X p k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ spBmin X p ≤ B_k X k
  let upper := srUpper X A (spBmin X p)
  let small := upper.filter fun k => ¬ 2 * spEnvelope X p k < ‖spF₀ X p (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutside : srAvg X outside test ≤ x X / 768 := by
    have hMixed : srAvg X outside (spMixed X p) ≤ 4 * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout : gridMean (P X) outside (spF₀ X p) ≤ 4 * x X * L X ^ 2 := by
        refine (div_le_div_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
            (grid_pos X).le).trans hF
      exact (mixed_avg_sq_le (filter_subset _ _)).trans
        ((mul_le_mul hFout hWhat (by unfold gridMean; positivity) (by positivity)).trans_eq (by ring))
    have hlog : 3072 ≤ L X ^ 3 := (hLogAt X (by omega)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (one_le_L hX1) (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * spMixed X p k) := by
        refine avg_le fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg X p k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside (spMixed X p) := by rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * (4 * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = 4 * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ (4 * x X) / 3072 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
      _ = _ := by ring
  have hbudget : (32 * 768 ^ 2) * L X ^ 12 ≤ x X ^ spLambda p := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 32 * 768 ^ 2 by norm_num)] using
      hBudget X (by omega)
  have hSmallBudget : 8 * x X * L X ^ 10 / x X ^ spLambda p ≤ x X / (4 * 768 ^ 2 * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = x X * ((32 * 768 ^ 2) * L X ^ 12) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hx.le
  have hLowEnergy : gridMean (P X) low (spF₀ X p) ≤ x X / (4 * 768 ^ 2 * L X ^ 2) :=
    (low_arc_mean_le hX3 hCard hCount (hLowAt X (by omega))).trans
      ((div_le_div_of_nonneg_right (by
          nlinarith only [mul_nonneg hx.le (pow_nonneg hL.le 10)]) (by positivity)).trans hSmallBudget)
  have hSmallEnergy : gridMean (P X) small (spF₀ X p) ≤ x X / (4 * 768 ^ 2 * L X ^ 2) :=
    (small_envelope_mean_le hX1 hCard (hEnergyAt X (by omega) A hNonempty hA.1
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
    avg_filter_add X _ _ (fun k => spBmin X p ≤ B_k X k)
  have hSplitUsable : srAvg X (spUsable X p A) test + srAvg X small test = srAvg X upper test :=
    avg_filter_add X _ _ (fun k => 2 * spEnvelope X p k < ‖spF₀ X p (α_k X k)‖)
  have hUsableBound := avg_le (X := X) (E := spUsable X p A) (fun k _ => hTest_le k)
  refine ⟨by linarith only [hx, hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper,
    hSplitUsable, hUsableBound], ?_⟩
  intro k hk d hd hdX
  obtain ⟨hkUpper, hSize⟩ := mem_filter.mp hk
  have hkSpec := (mem_filter.mp hkUpper).1
  have hStep := hStepAt X (by omega) k (hSpecGrid hkSpec) d hd hdX
  have hTriangle := norm_add_le (spF₀ X p (α_k X k) - stepError X d (α_k X k))
    (stepError X d (α_k X k))
  rw [sub_add_cancel] at hTriangle
  linarith only [hStep, hTriangle, hSize]

end

end Goldbach.Semiprime
