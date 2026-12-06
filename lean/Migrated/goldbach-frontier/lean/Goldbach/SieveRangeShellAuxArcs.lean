import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingShellAuxArc
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingGapAuxWeights
import Goldbach.PowerSavingRankRangeAuxUnit

/-! First-arc cancellation for the small model cutoff and a uniform step comparison. -/

namespace Goldbach

open Finset PowerSavingShell
open scoped Classical

noncomputable section

namespace SieveRangeShell

lemma eps_pos (p : SRParams) : 0 < srEps p := by
  unfold srEps srLambda srR
  linarith only [p.t_lt_a]

private lemma nu_nonneg (p : SRParams) : 0 ≤ srNu p := by
  unfold srNu
  linarith only [p.quarter_lt]

lemma cutoff_pos {X : ℕ} (hX : 1 ≤ X) (p : SRParams) : 1 ≤ srR₀ X p :=
  Nat.floor_pos.mpr (Real.one_le_rpow (one_le_x hX) (nu_nonneg p))

lemma cutoff_le_quarter {X : ℕ} (hX : 1 ≤ X) (p : SRParams) :
    (srR₀ X p : ℝ) ≤ x X ^ (1 / 4 : ℝ) :=
  (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) (by
      unfold srNu
      linarith only [p.t_lt_a, p.a_le_third]))

private lemma cutoff_le_sqrt {X : ℕ} (hX : 1 ≤ X) (p : SRParams) :
    (srR₀ X p : ℝ) ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact (cutoff_le_quarter hX p).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) (by norm_num))

lemma cutoff_log_le {X : ℕ} (hX : 1 ≤ X) (p : SRParams) :
    1 + Real.log (srR₀ X p : ℝ) ≤ L X := by
  have hcut := (cutoff_le_sqrt hX p).trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX)))
  exact one_add_log_le_L (cutoff_pos hX p) (hcut.trans (by linarith only [one_le_x hX]))

lemma cutoff_weight_le {X : ℕ} (hX : 1 ≤ X) (p : SRParams) :
    weightBound (srR₀ X p) ≤ 3 * L X ^ 2 := by
  unfold weightBound
  gcongr
  exact cutoff_log_le hX p

lemma denom_le_level (X : ℕ) (d : ArcData) : (d.q : ℝ) ≤ B X d :=
  le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))

private lemma arc_denom_le_sqrt {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    (d.q : ℝ) ≤ Real.sqrt (x X) :=
  (Nat.cast_le.mpr hd.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))

private lemma arc_beta_half {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    |d.β| ≤ 1 / 2 := by
  have hq : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hd.1
  have hQ : (1 : ℝ) ≤ Q X := Nat.one_le_cast.mpr (hd.1.trans hd.2.1)
  exact hd.2.2.2.1.trans (one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ (Q X : ℝ) + 1 by linarith).trans (le_mul_of_one_le_right (by positivity) hq)))

private lemma cast_Y (X : ℕ) : (Y X : ℝ) = 2 * x X := by simp [Y, x]

private lemma centered_eq (X : ℕ) (p : SRParams) (α : ℝ) :
    srF₀ X p α = S X α - expSum (model (srR₀ X p)) (Y X) α := by
  simp only [srF₀, S, expSum, ← sum_sub_distrib]
  exact sum_congr rfl fun n hn => by simp [srf₀, hn, sub_mul]

private def truncatedMain (X : ℕ) (p : SRParams) (d : ArcData) : ℂ :=
  (if d.q ≤ srR₀ X p then muOverPhi d.q else 0) * expSum (fun _ => 1) (Y X) d.β

private lemma model_arc_error :
    ∃ C : ℝ, 0 < C ∧ ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d →
      ‖expSum (model (srR₀ X p)) (Y X) α - truncatedMain X p d‖ ≤
        C * L X ^ 3 * Real.sqrt (x X) := by
  obtain ⟨C, hC, hModel⟩ := modelMajorArcBoundSharp
  obtain ⟨X₁, hX₁, hBudget⟩ := ps_log_budget_of 2 (1 / 4) 0 (by norm_num)
  refine ⟨9 * C, by positivity, fun p => ⟨X₁, hX₁, ?_⟩⟩
  intro X hX α d hd
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hq : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hd.1
  have hqS := arc_denom_le_sqrt hd
  have hR := cutoff_pos hX1 p
  have hRS := cutoff_le_sqrt hX1 p
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBudget' : 2 ≤ x X ^ (1 / 4 : ℝ) := by simpa using hBudget X hX
  have htwice : 2 * (srR₀ X p : ℝ) ≤ (Q X : ℝ) + 1 := calc
    _ ≤ x X ^ (1 / 4 : ℝ) * x X ^ (1 / 4 : ℝ) :=
      mul_le_mul hBudget' (cutoff_le_quarter hX1 p) (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = Real.sqrt (x X) := by rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; norm_num
    _ ≤ _ := hQlt.le
  have hβ : |d.β| ≤ 1 / (2 * (d.q : ℝ) * srR₀ X p) := by
    refine hd.2.2.2.1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    calc
      _ = (2 * (srR₀ X p : ℝ)) * d.q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htwice (Nat.cast_nonneg _)
  have hlog : 1 + Real.log (d.q : ℝ) ≤ L X :=
    one_add_log_le_L hd.1 ((hqS.trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX1)))).trans
      (by linarith only [hx]))
  have hbracket : (srR₀ X p : ℝ) / d.q + ((srR₀ X p : ℝ) + d.q) * (1 + Real.log d.q) ≤
      3 * L X * Real.sqrt (x X) := by
    have hquot : (srR₀ X p : ℝ) / d.q ≤ Real.sqrt (x X) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hd.1)).mpr
        (hRS.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hq))
    calc
      _ ≤ Real.sqrt (x X) * L X + (Real.sqrt (x X) + Real.sqrt (x X)) * L X :=
        add_le_add (hquot.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_L hX1)))
          (mul_le_mul (add_le_add hRS hqS) hlog
            (by linarith only [Real.log_natCast_nonneg d.q]) (by positivity))
      _ = _ := by ring
  rw [hd.2.2.2.2, Exc.expSum_add_int, truncatedMain]
  refine (hModel (srR₀ X p) d.q d.num (Y X) d.β (weightBound (srR₀ X p))
    hR hd.1 hd.2.2.1 (by unfold Y; omega) (ps_model_weights_of _ hR).1 hβ).trans ?_
  calc
    _ ≤ C * (3 * L X ^ 2) * (3 * L X * Real.sqrt (x X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_weight_le hX1 p) hC.le) hbracket
        (by have := Real.log_natCast_nonneg d.q; positivity) (by positivity)
    _ = _ := by ring

private lemma log_powers {X : ℕ} (hX : 1 ≤ X) : L X ≤ L X ^ 3 ∧ L X ^ 2 ≤ L X ^ 3 := by
  have hL := one_le_L hX
  exact ⟨by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 3),
    pow_le_pow_right₀ hL (by decide : 2 ≤ 3)⟩

private lemma prime_arc_error_scale {X : ℕ} {α : ℝ} {d : ArcData} (hX : 1 ≤ X)
    (hd : Arc (Q X) α d) :
    Real.sqrt (1 + (Y X : ℝ) * |d.β|) * Real.sqrt ((d.q : ℝ) * Y X) *
      Real.log (2 * (d.q : ℝ) * Y X) ^ 2 ≤ 8 * L X ^ 2 * Real.sqrt (x X * B X d) := by
  have hx := one_le_x hX
  have hx0 := zero_le_one.trans hx
  have hqR : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hd.1
  have hqX := (arc_denom_le_sqrt hd).trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  rw [cast_Y]
  have hsqrt : Real.sqrt (1 + 2 * x X * |d.β|) * Real.sqrt ((d.q : ℝ) * (2 * x X)) ≤
      2 * Real.sqrt (x X * B X d) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ Real.sqrt (4 * (x X * B X d)) := by
        apply Real.sqrt_le_sqrt
        unfold B
        nlinarith only [mul_nonneg hx0 (Nat.cast_nonneg d.q : (0 : ℝ) ≤ d.q)]
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have harg : 2 * (d.q : ℝ) * (2 * x X) ≤ (2 * x X) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hqX hx0]
  have harg1 : 1 ≤ 2 * (d.q : ℝ) * (2 * x X) := calc
    1 ≤ 2 * (1 : ℝ) * (2 * 1) := by norm_num
    _ ≤ _ := by gcongr
  have hlog : Real.log (2 * (d.q : ℝ) * (2 * x X)) ≤ 2 * L X := by
    have h := Real.log_le_log (zero_lt_one.trans_le harg1) harg
    rw [Real.log_pow] at h
    norm_num at h
    unfold L
    linarith only [h]
  calc
    _ ≤ (2 * Real.sqrt (x X * B X d)) * (2 * L X) ^ 2 :=
      mul_le_mul hsqrt (pow_le_pow_left₀ (Real.log_nonneg harg1) hlog 2) (by positivity) (by positivity)
    _ = _ := by ring

end SieveRangeShell

open SieveRangeShell

theorem sr_low_arc_of : sr_low_arc := by
  intro H p
  obtain ⟨K, hK, hPrime⟩ := majorArcSqrtBound_log_sq H
  obtain ⟨C, hC, hModel⟩ := model_arc_error
  obtain ⟨Xm, hXm, hModelAt⟩ := hModel p
  obtain ⟨Xl, _, hBudget⟩ := ps_log_budget_of (8 * K + C) (srEps p) 3 (eps_pos p)
  refine ⟨max Xm Xl, hXm.trans (le_max_left _ _), ?_⟩
  intro X hX α d hd hq
  have hX1 : 1 ≤ X := by omega
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L hX1)
  let main := muOverPhi d.q * expSum (fun _ => 1) (Y X) d.β
  have hprime : ‖S X α - main‖ ≤ 8 * K * L X ^ 2 * Real.sqrt (x X * B X d) := by
    rw [S, hd.2.2.2.2, Exc.expSum_add_int]
    refine (hPrime d.q d.num (Y X) d.β hd.1 hd.2.2.1 (by unfold Y; omega)
      (arc_beta_half hd)).trans ?_
    calc
      _ = K * (Real.sqrt (1 + (Y X : ℝ) * |d.β|) * Real.sqrt ((d.q : ℝ) * Y X) *
          Real.log (2 * (d.q : ℝ) * Y X) ^ 2) := by ring
      _ ≤ K * (8 * L X ^ 2 * Real.sqrt (x X * B X d)) :=
        mul_le_mul_of_nonneg_left (prime_arc_error_scale hX1 hd) hK.le
      _ = _ := by ring
  have hmodel : ‖expSum (model (srR₀ X p)) (Y X) α - main‖ ≤ C * L X ^ 3 * Real.sqrt (x X) := by
    simpa only [truncatedMain, hq, if_true] using hModelAt X (by omega) α d hd
  have hcenter : srF₀ X p α = (S X α - main) - (expSum (model (srR₀ X p)) (Y X) α - main) := by
    rw [centered_eq]
    ring
  have hB : 1 ≤ B X d := (Nat.one_le_cast.mpr hd.1).trans (denom_le_level X d)
  have hsqrt : Real.sqrt (x X) ≤ Real.sqrt (x X * B X d) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) hB)
  have hbudget : (8 * K + C) * L X ^ 3 ≤ x X ^ srEps p := by
    simpa only [abs_of_pos (show 0 < 8 * K + C by positivity)] using hBudget X (by omega)
  rw [hcenter]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 8 * K * L X ^ 3 * Real.sqrt (x X * B X d) +
        C * L X ^ 3 * Real.sqrt (x X * B X d) := by
      refine add_le_add (hprime.trans ?_) (hmodel.trans ?_)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (log_powers hX1).2 (by positivity)) (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (8 * K + C) * L X ^ 3 * Real.sqrt (x X * B X d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg _)

namespace SieveRangeShell

private lemma geometric_sum_le {X : ℕ} {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖expSum (fun _ => 1) (Y X) β‖ ≤ 4 * x X / (1 + x X * |β|) := by
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hphase (n : ℕ) : e ((n : ℝ) * β) = e β ^ n := by rw [mul_comm, Fourier.e_mul_nat]
  have hprod : ‖expSum (fun _ => 1) (Y X) β‖ * ‖e β - 1‖ ≤ 2 := by
    simpa only [expSum, one_mul, hphase] using
      ModelMajor.norm_geom_mul_le (e β) (Exc.norm_e β) (Y X)
  have hsin : 4 * |β| ≤ ‖e β - 1‖ := by
    rw [ModelMajor.norm_e_sub_one]
    linarith only [ModelMajor.two_abs_le_abs_sin_pi β hβ]
  have hweighted := (mul_le_mul_of_nonneg_left hsin (norm_nonneg _)).trans hprod
  have hlength := (Exc.norm_expSum_one_le (Y X) β).trans_eq (cast_Y X)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hlength, mul_le_mul_of_nonneg_left hweighted hx, hx]

private lemma rowScale_le_log {X d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ x X) :
    Progression.rowScale d ≤ 3 * L X := by
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  exact (Progression.rowScale_le d hd).trans
    (mul_le_mul_of_nonneg_left (one_add_log_le_L hd (hdX.trans (by linarith only [hx])))
      (by norm_num))

private lemma truncated_main_le {X : ℕ} {p : SRParams} {α : ℝ} {d : ArcData}
    (hX : 1 ≤ X) (hd : Arc (Q X) α d) :
    ‖truncatedMain X p d‖ ≤ 12 * L X * (x X / B X d) := by
  have hq : (0 : ℝ) < d.q := Nat.cast_pos.mpr hd.1
  have hqX := (arc_denom_le_sqrt hd).trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX)))
  have hmu : ‖muOverPhi d.q‖ ≤ 3 * L X / (d.q : ℝ) := by
    refine (Exc.norm_muOverPhi_le d.q).trans ?_
    calc
      _ = Progression.rowScale d.q / (d.q : ℝ) := by
        rw [Progression.rowScale, div_right_comm, div_self hq.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (rowScale_le_log hd.1 hqX) hq.le
  unfold truncatedMain
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L hX)
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hB := hq.trans_le (denom_le_level X d)
  split_ifs with h
  · rw [norm_mul]
    calc
      _ ≤ (3 * L X / (d.q : ℝ)) * (4 * x X / (1 + x X * |d.β|)) :=
        mul_le_mul hmu (geometric_sum_le (arc_beta_half hd)) (norm_nonneg _) (by positivity)
      _ = _ := by
        unfold B
        have hβpos : 0 < 1 + x X * |d.β| := by positivity
        field_simp [hq.ne', hβpos.ne']
        ring
  · rw [zero_mul, norm_zero]
    positivity

end SieveRangeShell

theorem sr_step_envelope_of (hDiv : sr_divisor_budget) (hSecond : sr_second_arc) :
    sr_step_envelope := by
  intro p
  obtain ⟨C, hC, hModel⟩ := model_arc_error
  obtain ⟨Xm, hXm, hModelAt⟩ := hModel p
  have hε := eps_pos p
  obtain ⟨Xd, _, hDivAt⟩ := hDiv (srEps p / 3) (by positivity)
  let K := 2 * C + 12 + 48
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Xl, _, hBudget⟩ := ps_log_budget_of K (srEps p - srEps p / 3) 3 (by linarith)
  refine ⟨max 16 (max Xm (max Xd Xl)), by omega, ?_⟩
  intro X hX k _ _ d hd hdX
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hL := one_le_L hX1
  let arc := (chosenArc X k).val
  have harc : Arc (Q X) (α_k X k) arc := (chosenArc X k).property (by omega)
  obtain ⟨hBlo, hBhi, arc', harc', hlo, hhi, hβ⟩ := hSecond X (α_k X k) arc (by omega) harc
  have hB : 0 < B_k X k := zero_lt_one.trans_le hBlo
  have hBhi' : B_k X k ≤ 2 * Real.sqrt (x X) := hBhi
  have hsqrt : Real.sqrt (x X) ≤ 2 * (x X / B_k X k) := by
    rw [← mul_div_assoc, le_div_iff₀ hB]
    calc
      _ ≤ Real.sqrt (x X) * (2 * Real.sqrt (x X)) :=
        mul_le_mul_of_nonneg_left hBhi' (Real.sqrt_nonneg _)
      _ = _ := by nlinarith only [Real.sq_sqrt hx.le]
  have hmodel : ‖expSum (model (srR₀ X p)) (Y X) (α_k X k)‖ ≤
      (2 * C + 12) * L X ^ 3 * (x X / B_k X k) := by
    let z := expSum (model (srR₀ X p)) (Y X) (α_k X k)
    let M := truncatedMain X p arc
    change ‖z‖ ≤ _
    calc
      _ = ‖(z - M) + M‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - M‖ + ‖M‖ := norm_add_le _ _
      _ ≤ C * L X ^ 3 * (2 * (x X / B_k X k)) + 12 * L X ^ 3 * (x X / B_k X k) := by
        refine add_le_add ((hModelAt X (by omega) _ _ harc).trans ?_)
          ((truncated_main_le hX1 harc (p := p)).trans ?_)
        · exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_powers hX1).1 (by norm_num)) (by positivity)
      _ = _ := by ring
  have hden : max (arc'.q : ℝ) (2 * (Y X : ℝ) / arc'.q) ≤ 16 * (x X / B_k X k) := by
    apply max_le
    · rw [mul_div_assoc] at hhi
      exact hhi.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · calc
        _ ≤ 2 * (Y X : ℝ) / (B_k X k / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = _ := by rw [cast_Y, div_div_eq_mul_div, mul_div_assoc]; ring
  have hdivisors := hDivAt X (by omega) d hd (by omega)
  have hscale := rowScale_le_log hd (Nat.cast_le.mpr hdX)
  have hunit : ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤
      48 * L X ^ 3 * x X ^ (srEps p / 3) * (x X / B_k X k) := calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) *
        max (arc'.q : ℝ) (2 * (Y X : ℝ) / arc'.q) :=
      PowerSavingRankRange.unit_expSum_le ps_interval_geom_of hd (Y X) arc' harc' hβ
    _ ≤ (3 * L X ^ 3 * x X ^ (srEps p / 3)) * (16 * (x X / B_k X k)) := by
      have hscale' := hscale.trans (mul_le_mul_of_nonneg_left (log_powers hX1).1 (by norm_num))
      exact mul_le_mul (mul_le_mul hscale' hdivisors (Nat.cast_nonneg _) (by positivity)) hden
        ((Nat.cast_nonneg arc'.q).trans (le_max_left _ _)) (by positivity)
    _ = _ := by ring
  have hmodel' : ‖expSum (model (srR₀ X p)) (Y X) (α_k X k)‖ ≤
      (2 * C + 12) * L X ^ 3 * x X ^ (srEps p / 3) * (x X / B_k X k) := by
    have hpow := Real.one_le_rpow (one_le_x hX1) (show 0 ≤ srEps p / 3 by positivity)
    exact hmodel.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hpow) (by positivity))
  have hbudget : K * L X ^ 3 ≤ x X ^ (srEps p - srEps p / 3) := by
    simpa only [abs_of_pos hK] using hBudget X (by omega)
  have hcancel : srF₀ X p (α_k X k) - stepError X d (α_k X k) =
      expSum (unitDensity d) (Y X) (α_k X k) - expSum (model (srR₀ X p)) (Y X) (α_k X k) := by
    rw [centered_eq, stepError]
    ring
  rw [hcancel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hunit hmodel'
    _ = (K * L X ^ 3) * x X ^ (srEps p / 3) * (x X / B_k X k) := by dsimp only [K]; ring
    _ ≤ (x X ^ (srEps p - srEps p / 3)) * x X ^ (srEps p / 3) * (x X / B_k X k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget (by positivity)) (by positivity)
    _ = _ := by rw [srEnvelope, ← Real.rpow_add hx, sub_add_cancel]

end
end Goldbach
