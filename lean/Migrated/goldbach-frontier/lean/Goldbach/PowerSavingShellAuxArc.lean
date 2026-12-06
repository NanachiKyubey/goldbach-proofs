import Goldbach.PowerSavingDefs
import Goldbach.MajorArcSqrt
import Goldbach.ModelMajor
import Goldbach.ProgressionAuxWeights

/-! Pointwise exponential-sum bounds for the lifted arcs of the power-saving proof. -/

namespace Goldbach.PowerSavingShell

open Finset
open scoped Classical

lemma one_le_x {X : ℕ} (hX : 1 ≤ X) : 1 ≤ x X := by
  change (1 : ℝ) ≤ (X : ℝ)
  exact_mod_cast hX

lemma xi_pos (p : PSExponents) : 0 < ξ p := by
  unfold ξ s
  exact div_pos p.s_pos (by norm_num)

lemma one_le_L {X : ℕ} (hX : 1 ≤ X) : 1 ≤ L X := by
  have h := Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [one_le_x hX])
  unfold L
  linarith only [h]

lemma one_add_log_le_L {X t : ℕ} (ht : 0 < t) (htX : (t : ℝ) ≤ 2 * x X) :
    1 + Real.log t ≤ L X :=
  add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr ht) htX) 1

lemma cutoff_le (X : ℕ) : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)

lemma cutoff_pos {X : ℕ} (hX : 1 ≤ X) : 0 < Q₀ X :=
  Nat.floor_pos.mpr (Real.one_le_rpow (one_le_x hX) (by norm_num))

lemma cutoff_le_sqrt {X : ℕ} (hX : 1 ≤ X) : (Q₀ X : ℝ) ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact (cutoff_le X).trans (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) (by norm_num))

lemma weight_le {X : ℕ} (hX : 1 ≤ X) : W X ≤ 3 * L X ^ 2 := by
  have ht : (Q₀ X : ℝ) ≤ 2 * x X :=
    (cutoff_le_sqrt hX).trans ((Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX))).trans (by
      linarith only [one_le_x hX]))
  have hlog := one_add_log_le_L (cutoff_pos hX) ht
  have hnonneg := Real.log_natCast_nonneg (Q₀ X)
  unfold W weightBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hnonneg]) hlog 2)
    (by norm_num)

private lemma arc_scale {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    1 ≤ B X d ∧ B X d ≤ 2 * Real.sqrt (x X) := by
  obtain ⟨hq, hqQ, _, hβ, _⟩ := hd
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hqR : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hQle : (Q X : ℝ) ≤ Real.sqrt (x X) := Nat.floor_le (Real.sqrt_nonneg _)
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQpos : (0 : ℝ) < (Q X : ℝ) + 1 := by positivity
  have hqβ : (d.q : ℝ) * |d.β| ≤ 1 / ((Q X : ℝ) + 1) := by
    calc
      _ ≤ (d.q : ℝ) * (1 / (((Q X : ℝ) + 1) * d.q)) :=
        mul_le_mul_of_nonneg_left hβ hqR.le
      _ = _ := by field_simp [hqR.ne', hQpos.ne']
  have htail : x X * (1 / ((Q X : ℝ) + 1)) ≤ Real.sqrt (x X) := by
    rw [mul_one_div, div_le_iff₀ hQpos]
    calc
      _ = Real.sqrt (x X) * Real.sqrt (x X) := (Real.mul_self_sqrt hx).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hQlt.le (Real.sqrt_nonneg _)
  have hB : B X d = (d.q : ℝ) + x X * ((d.q : ℝ) * |d.β|) := by
    unfold B
    ring
  rw [hB]
  constructor
  · exact (Nat.one_le_cast.mpr hq).trans (le_add_of_nonneg_right
      (mul_nonneg hx (mul_nonneg hqR.le (abs_nonneg _))))
  · calc
      _ ≤ Real.sqrt (x X) + x X * (1 / ((Q X : ℝ) + 1)) :=
        add_le_add ((Nat.cast_le.mpr hqQ).trans hQle) (mul_le_mul_of_nonneg_left hqβ hx)
      _ ≤ Real.sqrt (x X) + Real.sqrt (x X) := add_le_add_right htail _
      _ = _ := by ring

private lemma model_arc_width {X : ℕ} {d : ArcData} (hX : 1 ≤ X) (hq : 0 < d.q)
    (hcut : 2 ≤ x X ^ (1 / 6 : ℝ))
    (hβ : |d.β| ≤ 1 / (((Q X : ℝ) + 1) * d.q)) :
    |d.β| ≤ 1 / (2 * (d.q : ℝ) * Q₀ X) := by
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX)
  have hqR : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hQ₀ := cutoff_pos hX
  have htwice : 2 * (Q₀ X : ℝ) ≤ Real.sqrt (x X) := by
    calc
      _ ≤ 2 * x X ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left (cutoff_le X) (by norm_num)
      _ ≤ x X ^ (1 / 6 : ℝ) * x X ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]
        norm_num
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  refine hβ.trans (one_div_le_one_div_of_le (by positivity) ?_)
  calc
    _ = (2 * (Q₀ X : ℝ)) * (d.q : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (htwice.trans hQlt.le) hqR.le

private lemma geometric_sum_le {X : ℕ} (hx : 0 < x X) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖expSum (fun _ => 1) (Y X) β‖ ≤ 4 * x X / (1 + x X * |β|) := by
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hden : 0 < 1 + x X * |β| := by positivity
  by_cases ht : x X * |β| ≤ 1
  · refine ((Exc.norm_expSum_one_le (Y X) β).trans_eq hY).trans ?_
    rw [le_div_iff₀ hden]
    calc
      _ ≤ (2 * x X) * 2 := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
      _ = _ := by ring
  · have hb : 0 < |β| := by
      by_contra! h
      have hz := le_antisymm h (abs_nonneg β)
      simp [hz] at ht
    have hphase (n : ℕ) : e ((n : ℝ) * β) = e β ^ n := by
      rw [mul_comm, Fourier.e_mul_nat]
    have hprod : ‖expSum (fun _ => 1) (Y X) β‖ * ‖e β - 1‖ ≤ 2 := by
      simpa only [expSum, one_mul, hphase] using
        ModelMajor.norm_geom_mul_le (e β) (Exc.norm_e β) (Y X)
    have hsin : 4 * |β| ≤ ‖e β - 1‖ := by
      rw [ModelMajor.norm_e_sub_one]
      linarith only [ModelMajor.two_abs_le_abs_sin_pi β hβ]
    have hinv : ‖expSum (fun _ => 1) (Y X) β‖ ≤ 1 / (2 * |β|) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * |β|)]
      have h := mul_le_mul_of_nonneg_left hsin (norm_nonneg (expSum (fun _ => 1) (Y X) β))
      nlinarith only [h, hprod]
    refine hinv.trans ((div_le_div_iff₀ (by positivity) hden).mpr ?_)
    nlinarith only [lt_of_not_ge ht]

private lemma main_term_le {X : ℕ} {d : ArcData} (hx : 0 < x X) (hq : 0 < d.q)
    (hqX : (d.q : ℝ) ≤ x X) (hβ : |d.β| ≤ 1 / 2) :
    ‖muOverPhi d.q * expSum (fun _ => 1) (Y X) d.β‖ ≤ 12 * L X * (x X / B X d) := by
  have hqR : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hden : 0 < 1 + x X * |d.β| := by positivity
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L (Nat.cast_pos.mp hx))
  have hlog := one_add_log_le_L hq (hqX.trans (by linarith only [hx]))
  have hratio : Progression.rowScale d.q ≤ 3 * L X :=
    (Progression.rowScale_le d.q hq).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hmu : ‖muOverPhi d.q‖ ≤ 3 * L X / (d.q : ℝ) := by
    refine (Exc.norm_muOverPhi_le d.q).trans ?_
    calc
      _ = Progression.rowScale d.q / (d.q : ℝ) := by
        rw [Progression.rowScale, div_right_comm, div_self hqR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hratio hqR.le
  rw [norm_mul]
  calc
    _ ≤ (3 * L X / (d.q : ℝ)) * (4 * x X / (1 + x X * |d.β|)) :=
      mul_le_mul hmu (geometric_sum_le hx hβ) (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold B
      field_simp [hqR.ne', hden.ne']
      ring

private lemma missing_main_scale {X : ℕ} {d : ArcData} (hx : 0 < x X) (hB : 1 ≤ B X d)
    (hq : Q₀ X < d.q) : x X / B X d ≤ Real.sqrt (x X * B X d) := by
  have hfloor : x X ^ (1 / 3 : ℝ) < (Q₀ X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqB : (d.q : ℝ) ≤ B X d := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (by positivity))
  have hq' : (Q₀ X : ℝ) + 1 ≤ d.q := by
    exact_mod_cast hq
  have hcube : x X ≤ B X d ^ 3 := calc
    _ = (x X ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((hfloor.le.trans hq').trans hqB) 3
  have hBpos : 0 < B X d := zero_lt_one.trans_le hB
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity : 0 < B X d ^ 2)]
  calc
    _ = x X * x X := by ring
    _ ≤ x X * B X d ^ 3 := mul_le_mul_of_nonneg_left hcube hx.le
    _ = _ := by ring

private lemma prime_error_scale {X : ℕ} {d : ArcData} (hx : 1 ≤ x X)
    (hq : 0 < d.q) (hqX : (d.q : ℝ) ≤ x X) :
    Real.sqrt (1 + (Y X : ℝ) * |d.β|) * Real.sqrt ((d.q : ℝ) * Y X) *
      Real.log (2 * (d.q : ℝ) * Y X) ^ 2 ≤
      8 * L X ^ 2 * Real.sqrt (x X * B X d) := by
  have hx0 : 0 ≤ x X := zero_le_one.trans hx
  have hqR : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hq
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  rw [hY]
  have hsqrt : Real.sqrt (1 + 2 * x X * |d.β|) * Real.sqrt ((d.q : ℝ) * (2 * x X)) ≤
      2 * Real.sqrt (x X * B X d) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ Real.sqrt (4 * (x X * B X d)) := by
        apply Real.sqrt_le_sqrt
        unfold B
        nlinarith only [mul_nonneg hx0 (Nat.cast_nonneg d.q : (0 : ℝ) ≤ d.q)]
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]]
  have harg : 2 * (d.q : ℝ) * (2 * x X) ≤ (2 * x X) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hqX hx0]
  have harg1 : 1 ≤ 2 * (d.q : ℝ) * (2 * x X) := by
    calc
      1 = 2 * (1 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := by
        gcongr
        linarith only [hx]
  have hlog : Real.log (2 * (d.q : ℝ) * (2 * x X)) ≤ 2 * L X := by
    have h := Real.log_le_log (zero_lt_one.trans_le harg1) harg
    rw [Real.log_pow] at h
    norm_num at h
    unfold L
    linarith only [h]
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg harg1) hlog 2
  calc
    _ ≤ (2 * Real.sqrt (x X * B X d)) * (2 * L X) ^ 2 :=
      mul_le_mul hsqrt hlog2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

private lemma model_error_scale {X q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqQ : q ≤ Q X) :
    W X * ((Q₀ X : ℝ) / q + ((Q₀ X : ℝ) + q) * (1 + Real.log q)) ≤
      9 * L X ^ 3 * Real.sqrt (x X) := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hqS : (q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqX : (q : ℝ) ≤ x X := hqS.trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX)))
  have hlog := one_add_log_le_L hq (hqX.trans (by linarith only [one_le_x hX]))
  have hR := cutoff_le_sqrt hX
  have hquot : (Q₀ X : ℝ) / q ≤ Real.sqrt (x X) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact hR.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hqR)
  have hsum : (Q₀ X : ℝ) + q ≤ 2 * Real.sqrt (x X) := by linarith only [hR, hqS]
  have hl := one_le_L hX
  have hlog0 := Real.log_natCast_nonneg q
  have hbracket : (Q₀ X : ℝ) / q + ((Q₀ X : ℝ) + q) * (1 + Real.log q) ≤
      3 * L X * Real.sqrt (x X) := by
    calc
      _ ≤ Real.sqrt (x X) * L X + (2 * Real.sqrt (x X)) * L X :=
        add_le_add (hquot.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hl))
          (mul_le_mul hsum hlog (by linarith only [hlog0]) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (3 * L X ^ 2) * (3 * L X * Real.sqrt (x X)) :=
      mul_le_mul (weight_le hX) hbracket (by positivity) (by positivity)
    _ = _ := by ring

private lemma centered_eq (X : ℕ) (α : ℝ) : F X α = S X α - Sg X α := by
  simp only [F, S, Sg, f, expSum, sub_mul, sum_sub_distrib]

private lemma sqrt_arc_le {X : ℕ} {d : ArcData} (hx : 0 < x X)
    (hB : B X d ≤ 2 * Real.sqrt (x X)) :
    Real.sqrt (x X * B X d) ≤ 2 * x X ^ (3 / 4 : ℝ) := by
  have hxS : x X * Real.sqrt (x X) = x X ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  calc
    _ ≤ Real.sqrt (2 * (x X * Real.sqrt (x X))) := by
      apply Real.sqrt_le_sqrt
      rw [show 2 * (x X * Real.sqrt (x X)) = x X * (2 * Real.sqrt (x X)) by ring]
      exact mul_le_mul_of_nonneg_left hB hx.le
    _ = Real.sqrt 2 * x X ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hxS, Real.sqrt_eq_rpow (x X ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul hx.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
      (Real.rpow_nonneg hx.le _)

theorem arc_bounds (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_arc_bounds := by
  intro H p
  obtain ⟨K, hK, hPrime⟩ := majorArcSqrtBound_log_sq H
  obtain ⟨C, hC, hModel⟩ := modelMajorArcBoundSharp
  let E : ℝ := 8 * K + 9 * C + 12
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨Xc, hXc, hCut⟩ := hLog 2 (1 / 6) 0 (by norm_num)
  obtain ⟨Xl, hXl, hLoss⟩ := hLog (2 * E) (ξ p) 3 (xi_pos p)
  refine ⟨max Xc Xl, hXc.trans (le_max_left _ _), ?_⟩
  intro X hX α d hd
  have hX1 : 1 ≤ X := by omega
  have hx := one_le_x hX1
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hL := one_le_L hX1
  have hL2 : L X ^ 2 ≤ L X ^ 3 := by
    rw [pow_succ (L X) 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hL
  have hL3 : L X ≤ L X ^ 3 := by
    exact (by simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1 ≤ 3)))
  have hcut : 2 ≤ x X ^ (1 / 6 : ℝ) := by
    simpa using hCut X ((le_max_left _ _).trans hX)
  have h2E : 0 < 2 * E := by positivity
  have hloss : 2 * E * L X ^ 3 ≤ x X ^ ξ p := by
    simpa only [abs_of_pos h2E] using hLoss X ((le_max_right _ _).trans hX)
  have hloss' : E * L X ^ 3 ≤ x X ^ ξ p := by
    nlinarith only [hloss, mul_nonneg hE.le (pow_nonneg (zero_le_one.trans hL) 3)]
  obtain ⟨hBlo, hBhi⟩ := arc_scale hd
  obtain ⟨hq, hqQ, hcop, hβ, hα⟩ := hd
  have hqR : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hq
  have hqX : (d.q : ℝ) ≤ x X :=
    ((Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hβhalf : |d.β| ≤ 1 / 2 := by
    refine hβ.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have hQ : (1 : ℝ) ≤ Q X := Nat.one_le_cast.mpr (hq.trans hqQ)
    have hBase : 2 ≤ (Q X : ℝ) + 1 := by linarith only [hQ]
    exact hBase.trans (le_mul_of_one_le_right (by positivity) hqR)
  have hY : 2 ≤ Y X := by unfold Y; omega
  let M := muOverPhi d.q * expSum (fun _ => 1) (Y X) d.β
  let M₀ := (if d.q ≤ Q₀ X then muOverPhi d.q else 0) * expSum (fun _ => 1) (Y X) d.β
  have hTrunc : M₀ = if d.q ≤ Q₀ X then M else 0 := by
    by_cases h : d.q ≤ Q₀ X <;> simp [M₀, M, h]
  have hmain : ‖M‖ ≤ 12 * L X * (x X / B X d) := main_term_le hxpos hq hqX hβhalf
  have hprime : ‖S X α - M‖ ≤ 8 * K * L X ^ 2 * Real.sqrt (x X * B X d) := by
    rw [hα, S, Exc.expSum_add_int]
    refine (hPrime d.q d.num (Y X) d.β hq hcop hY hβhalf).trans ?_
    calc
      _ = K * (Real.sqrt (1 + (Y X : ℝ) * |d.β|) * Real.sqrt ((d.q : ℝ) * Y X) *
          Real.log (2 * (d.q : ℝ) * Y X) ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (prime_error_scale hx hq hqX) hK.le).trans_eq (by ring)
  have hmodel : ‖Sg X α - M₀‖ ≤ 9 * C * L X ^ 3 * Real.sqrt (x X) := by
    have hR := cutoff_pos hX1
    rw [hα, Sg, Exc.expSum_add_int]
    refine (hModel (Q₀ X) d.q d.num (Y X) d.β (W X) hR hq hcop (by omega)
      (hWeights (Q₀ X) hR).1 (model_arc_width hX1 hq hcut hβ)).trans ?_
    calc
      _ = C * (W X * ((Q₀ X : ℝ) / d.q + ((Q₀ X : ℝ) + d.q) *
          (1 + Real.log d.q))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (model_error_scale hX1 hq hqQ) hC.le).trans_eq (by ring)
  have hBpos : 0 < B X d := zero_lt_one.trans_le hBlo
  have hMiss : ‖M - M₀‖ ≤ 12 * L X * Real.sqrt (x X * B X d) := by
    by_cases h : d.q ≤ Q₀ X
    · rw [hTrunc, if_pos h, sub_self, norm_zero]
      positivity
    · rw [hTrunc, if_neg h, sub_zero]
      exact hmain.trans (mul_le_mul_of_nonneg_left (missing_main_scale hxpos hBlo (lt_of_not_ge h))
        (by positivity))
  have hSqrt : Real.sqrt (x X) ≤ Real.sqrt (x X * B X d) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hxpos.le hBlo)
  have hF : ‖F X α‖ ≤ E * L X ^ 3 * Real.sqrt (x X * B X d) := by
    calc
      _ = ‖(S X α - M) - (Sg X α - M₀) + (M - M₀)‖ := by
        rw [centered_eq]
        congr 1
        ring
      _ ≤ ‖S X α - M‖ + ‖Sg X α - M₀‖ + ‖M - M₀‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (8 * K * L X ^ 3 * Real.sqrt (x X * B X d)) +
          (9 * C * L X ^ 3 * Real.sqrt (x X * B X d)) +
          (12 * L X ^ 3 * Real.sqrt (x X * B X d)) := by
        gcongr
        · exact hprime.trans (by gcongr)
        · exact hmodel.trans (by gcongr)
        · exact hMiss.trans (by gcongr)
      _ = _ := by dsimp only [E]; ring
  have hMainTrunc : ‖M₀‖ ≤ ‖M‖ := by
    by_cases h : d.q ≤ Q₀ X
    · rw [hTrunc, if_pos h]
    · rw [hTrunc, if_neg h, norm_zero]
      exact norm_nonneg _
  let U := max (Real.sqrt (x X)) (x X / B X d)
  have hU : 0 ≤ U := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hSg : ‖Sg X α‖ ≤ (9 * C + 12) * L X ^ 3 * U := by
    calc
      _ = ‖(Sg X α - M₀) + M₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖Sg X α - M₀‖ + ‖M₀‖ := norm_add_le _ _
      _ ≤ 9 * C * L X ^ 3 * U + 12 * L X ^ 3 * U := by
        gcongr
        · exact hmodel.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        · exact (hMainTrunc.trans hmain).trans (by
            gcongr
            exact le_max_right _ _)
      _ = _ := by ring
  refine ⟨hBlo, hBhi, hF.trans (mul_le_mul_of_nonneg_right hloss' (Real.sqrt_nonneg _)), ?_, ?_⟩
  · calc
      _ ≤ E * L X ^ 3 * (2 * x X ^ (3 / 4 : ℝ)) :=
        hF.trans (mul_le_mul_of_nonneg_left (sqrt_arc_le hxpos hBhi) (by positivity))
      _ = (2 * E * L X ^ 3) * x X ^ (3 / 4 : ℝ) := by ring
      _ ≤ x X ^ ξ p * x X ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hloss (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos, add_comm]
  · calc
      _ ≤ (9 * C + 12) * L X ^ 3 * U := hSg
      _ ≤ E * L X ^ 3 * U := by
        gcongr
        dsimp only [E]
        linarith only [hK]
      _ ≤ _ := mul_le_mul_of_nonneg_right hloss' hU

end Goldbach.PowerSavingShell
