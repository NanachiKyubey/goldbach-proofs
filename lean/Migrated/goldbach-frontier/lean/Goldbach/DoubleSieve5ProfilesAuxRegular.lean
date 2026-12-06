import Goldbach.DoubleSieve5Profiles
import Goldbach.DoubleSieve5ProfilesAuxStability
import Goldbach.DoubleSieve5ProfilesAuxWeights

/-! Absolute approximation of the ramp profiles by their limiting box masses. -/

namespace Goldbach.DS5Profile

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

theorem movingCutoff_close {X : ℕ} (hX : 1 < X) {g : Layout} (ht : 0 < g.cutoff) :
    g.cutoff ≤ movingCutoff g X ∧
      movingCutoff g X - g.cutoff ≤ (g.cutoff + 1) / Real.log (x X) := by
  let t := g.cutoff
  let u := x (Y X) ^ t
  let z := sr2Z (Y X) t
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hx₀ : 0 < x X := by linarith
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hlog := Real.log_pos hx
  have hu : 1 < u := Real.one_lt_rpow hy ht
  have hz : u ≤ (z : ℝ) := Nat.le_ceil _
  have hz₂ : (z : ℝ) ≤ 2 * u := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hyLog : Real.log (x (Y X)) = Real.log 2 + Real.log (x X) := by
    have he : x (Y X) = 2 * x X := by simp [x, Y]
    rw [he, Real.log_mul (by norm_num) hx₀.ne']
  have hlog₂₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog₂₁ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    norm_num at h
    exact h
  have hl := Real.log_le_log (by linarith : 0 < u) hz
  have hh := Real.log_le_log (by linarith : (0 : ℝ) < z) hz₂
  dsimp only [u] at hl hh
  rw [Real.log_rpow (by linarith : 0 < x (Y X)), hyLog] at hl
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith : 0 < x (Y X)) _).ne',
    Real.log_rpow (by linarith : 0 < x (Y X)), hyLog] at hh
  change t ≤ Real.log (z : ℝ) / Real.log (x X) ∧
    Real.log (z : ℝ) / Real.log (x X) - t ≤ (t + 1) / Real.log (x X)
  constructor
  · exact (le_div_iff₀ hlog).mpr (by nlinarith [mul_nonneg ht.le hlog₂₀])
  · have h : Real.log (z : ℝ) ≤ t * Real.log (x X) + (t + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog₂₁ ht.le]
    calc _ ≤ (t * Real.log (x X) + (t + 1)) / Real.log (x X) - t :=
           sub_le_sub_right (div_le_div_of_nonneg_right h hlog.le) _
      _ = _ := by field_simp; ring

private theorem clippedBox_bounded {k : ℕ} {z : ℝ} (hz : 1 / 8 ≤ z) (hz' : z ≤ 2) (j : FineBox k) :
    ∀ ab ∈ clippedBox z j, (1 / 8 : ℝ) ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 2 := by
  intro ab hab
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hab
  dsimp only
  have hm : (0 : ℝ) < mesh := by norm_num [mesh]
  have hle : cellLo (j i).val ≤ cellHi (j i).val := by
    unfold cellLo cellHi
    push_cast
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hm.le
  have hhi : cellHi (j i).val ≤ 2 := by
    unfold cellHi
    have h := Nat.succ_le_of_lt (j i).isLt
    exact (div_le_iff₀ hm).mpr (by exact_mod_cast h)
  exact ⟨hz.trans (le_max_right ..), max_le_max_right _ hle, max_le hhi hz'⟩

private theorem clippedBox_displacement {k : ℕ} (s t : ℝ) (j : FineBox k) :
    List.Forall₂ (fun e e' : ℝ × ℝ => |e.1 - e'.1| + |e.2 - e'.2| ≤ 2 * |s - t|)
      (clippedBox s j) (clippedBox t j) := by
  have h (c : ℝ) : |max c s - max c t| ≤ |s - t| := by
    simpa using abs_max_sub_max_le_max c s c t
  induction k with
  | zero => simp [clippedBox]
  | succ k ih =>
    simp only [clippedBox, List.ofFn_succ]
    apply List.Forall₂.cons _ (ih (fun i => j i.succ))
    dsimp only
    linarith [h (cellLo (j 0).val), h (cellHi (j 0).val)]

theorem log_scaled_close {X : ℕ} (hX : 1 < X) {v : ℝ}
    (hv : x X / 16 ≤ v) (hv' : v ≤ 2 * x X) :
    |Real.log v / Real.log (x X) - 1| ≤ 4 / Real.log (x X) := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hx₀ : 0 < x X := by linarith
  have hlog := Real.log_pos hx
  have hv₀ : 0 < v := (div_pos hx₀ (by norm_num : (0 : ℝ) < 16)).trans_le hv
  have hl := Real.log_le_log (div_pos hx₀ (by norm_num : (0 : ℝ) < 16)) hv
  have hh := Real.log_le_log hv₀ hv'
  have h₂ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    norm_num at h
    exact h
  have h₁₆ : Real.log 16 ≤ 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  rw [Real.log_div hx₀.ne' (by norm_num)] at hl
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hh
  rw [← div_self hlog.ne', ← sub_div, abs_div, abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def unitMass {k : ℕ} (g : Layout) (X n : ℕ) (j : FineBox k) : ℝ :=
  Real.log (x X) * (DSBox.cont (continuousBox g X j) n -
    DSBox.cont (continuousBox g X j) (↑(n - 1 : ℕ)))

private theorem unitMass_eq {k X n : ℕ} {g : Layout} (hX : 1 < X) (hn : 2 ≤ n)
    (hk : 2 ≤ k) (h₀ : (1 / 8 : ℝ) ≤ movingCutoff g X) (h₁ : movingCutoff g X ≤ 2) (j : FineBox k) :
    unitMass g X n j = ∫ v in ((n : ℝ) - 1)..n,
      sliceDensity (clippedBox (movingCutoff g X) j) (Real.log v / Real.log (x X)) := by
  unfold unitMass continuousBox
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact box_coarea (Nat.one_lt_cast.mpr hX) (by norm_num : (0 : ℝ) < 1 / 8)
    (by intro h; have := congrArg List.length h; simp [clippedBox] at this; omega)
    (clippedBox_bounded h₀ h₁ j) (by linarith) (by linarith)

private def densityErrorConstant : ℝ := 128 ^ 7 * (4 * 136 + 7 * 32)

private theorem unitMass_close {k X n : ℕ} {g : Layout} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hX : 16 ≤ X) (hlog : 1 ≤ Real.log (x X)) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7)
    (hn : X / 8 < n) (hn' : n ≤ Y X) (j : FineBox k) :
    |unitMass g X n j - sliceDensity (clippedBox g.cutoff j) 1| ≤
      densityErrorConstant / Real.log (x X) := by
  let l := clippedBox (movingCutoff g X) j
  let l' := clippedBox g.cutoff j
  let c := sliceDensity l' 1
  let ℓ := Real.log (x X)
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; linarith
  obtain ⟨hcut₀, hcut₁⟩ := movingCutoff_close (by omega : 1 < X) (by linarith : 0 < g.cutoff)
  have hb₀ : (1 / 8 : ℝ) ≤ movingCutoff g X := ht.le.trans hcut₀
  have hb₁ : movingCutoff g X ≤ 2 := by
    have he : (g.cutoff + 1) / ℓ ≤ g.cutoff + 1 := (div_le_iff₀ hℓ).mpr
      (le_mul_of_one_le_right (by linarith) hlog)
    linarith
  have hn₂ : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hxR : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hnlo : x X ≤ 8 * (n : ℝ) := by unfold x; exact_mod_cast (show X ≤ 8 * n by omega)
  have hnhi : (n : ℝ) ≤ 2 * x X := by unfold x Y at *; exact_mod_cast hn'
  have hlen : l.length = k := by simp [l, clippedBox]
  have hl := clippedBox_bounded hb₀ hb₁ j
  have hl' := clippedBox_bounded ht.le (by linarith : g.cutoff ≤ 2) j
  have hlen0 : 2 ≤ l.length := by rwa [hlen]
  have htAbs : |movingCutoff g X - g.cutoff| ≤ 2 / ℓ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hcut₀)]
    exact hcut₁.trans (div_le_div_of_nonneg_right (by linarith) hℓ.le)
  have hδ : 2 * |movingCutoff g X - g.cutoff| ≤ 4 / ℓ :=
    (mul_le_mul_of_nonneg_left htAbs (by norm_num)).trans_eq (by ring)
  have hE (v : ℝ) (hv₀ : x X / 16 ≤ v) (hv₁ : v ≤ 2 * x X) :
      |sliceDensity l (Real.log v / ℓ) - c| ≤ densityErrorConstant / ℓ := by
    let d := Real.log v / ℓ - 1
    have hd : |d| ≤ 4 / ℓ := log_scaled_close (by omega) hv₀ hv₁
    have hL := sliceDensity_translation_error (by norm_num : (0 : ℝ) < 1 / 8) hlen0 hl 1 d
    have he : 1 + d = Real.log v / ℓ := by dsimp [d]; ring
    rw [he, hlen] at hL
    norm_num at hL
    have hD := sliceDensity_endpoint_error (by norm_num : (0 : ℝ) < 1 / 8)
      (by positivity : 0 ≤ 2 * |movingCutoff g X - g.cutoff|) hlen0 hl hl'
      (clippedBox_displacement (movingCutoff g X) g.cutoff j) 1
    rw [hlen] at hD
    norm_num at hD
    have hp : (128 : ℝ) ^ (k - 1) ≤ 128 ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hkr : (k : ℝ) ≤ 7 := by exact_mod_cast hk'
    have hL' : |sliceDensity l (Real.log v / ℓ) - sliceDensity l 1| ≤
        (128 : ℝ) ^ 7 * 136 * (4 / ℓ) := hL.trans (by gcongr)
    have hD' : |sliceDensity l 1 - sliceDensity l' 1| ≤ (7 : ℝ) * 128 ^ 7 * (32 / ℓ) := by
      refine hD.trans ?_
      have hh : 2 * |movingCutoff g X - g.cutoff| / (1 / 8 : ℝ) ≤ 32 / ℓ := by
        exact (div_le_div_of_nonneg_right hδ (by norm_num)).trans_eq (by ring)
      exact mul_le_mul (mul_le_mul hkr hp (by positivity) (by norm_num)) hh (by positivity) (by positivity)
    calc _ ≤ |sliceDensity l (Real.log v / ℓ) - sliceDensity l 1| + |sliceDensity l 1 - c| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add hL' hD').trans_eq (by unfold densityErrorConstant; ring)
  rw [unitMass_eq (by omega) hn₂ hk hb₀ hb₁]
  have hmeas : Measurable fun v : ℝ => sliceDensity l (Real.log v / ℓ) :=
    (sliceDensity_measurable fun e he => (hl e he).2.1).comp (Real.measurable_log.div_const _)
  have hi := DSBox.intervalIntegrable_of_bdd hmeas (a := (n : ℝ) - 1) (b := (n : ℝ))
    (fun v => by
      rw [abs_of_nonneg (sliceDensity_nonneg (fun e he => ⟨by linarith [(hl e he).1], (hl e he).2.1⟩) _)]
      exact sliceDensity_le (by norm_num : (0 : ℝ) < 1 / 8) hl _)
  have hconstant : (∫ _ in ((n : ℝ) - 1)..(n : ℝ), c) = c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  change |(∫ v in ((n : ℝ) - 1)..(n : ℝ), sliceDensity l (Real.log v / ℓ)) - c| ≤ _
  rw [← hconstant, ← intervalIntegral.integral_sub hi intervalIntegrable_const, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v =>
      sliceDensity l (Real.log v / ℓ) - c) (C := densityErrorConstant / ℓ)
    (a := (n : ℝ) - 1) (b := (n : ℝ)) (fun v hv => by
      rw [Set.uIoc_of_le (by linarith : (n : ℝ) - 1 ≤ n)] at hv
      rw [Real.norm_eq_abs]
      exact hE v (by linarith [hv.1]) (hv.2.trans hnhi))
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one, one_mul] using hnorm

private def combine (neg : Bool) (g : Layout) (τ : Table) (F : (k : ℕ) → FineBox (k + 1) → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 6, (1 / ((k + 1).factorial : ℝ)) * ∑ j : FineBox (k + 1), boxShare neg g τ j * F k j

private theorem combine_error {neg : Bool} {g : Layout} {τ : Table} (hτ : TableOK τ)
    (F G : (k : ℕ) → FineBox (k + 1) → ℝ) {E : ℝ} (_hE : 0 ≤ E)
    (h : ∀ k ∈ Icc 1 6, ∀ j, |F k j - G k j| ≤ E) :
    |combine neg g τ F - combine neg g τ G| ≤ combine neg g τ (fun _ _ => 1) * E := by
  unfold combine
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((k + 1).factorial : ℝ)),
    ← sum_sub_distrib, mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hj := (boxShare_bounds hk' neg g hτ j).1
  rw [← mul_sub, abs_mul, abs_of_nonneg hj, mul_one]
  exact mul_le_mul_of_nonneg_left (h k hk j) hj

private theorem combine_budget_nonneg {neg : Bool} {g : Layout} {τ : Table} (hτ : TableOK τ) :
    0 ≤ combine neg g τ (fun _ _ => 1) := by
  unfold combine
  refine sum_nonneg fun k hk => mul_nonneg (by positivity) (sum_nonneg fun j _ => ?_)
  have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
  simpa using (boxShare_bounds hk' neg g hτ j).1

private theorem positiveProfile_eq_combine (neg : Bool) (g : Layout) (τ : Table) (w : DSWeight) (X n : ℕ) :
    positiveProfile neg g τ w X n = w X n * combine neg g τ (fun _ j => unitMass g X n j) := by
  unfold positiveProfile combine
  rw [mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold unitMass
  ring

/-- Uniform convergence for the actual continuous box profiles on either ramp. -/
theorem positiveProfile_uniform {g : Layout} {τ : Table} (hτ : TableOK τ)
    (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (neg : Bool) {w : DSWeight}
    (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1)
    (hs : ∀ X, 16 ≤ X → ∀ n, w X n ≠ 0 → X / 8 < n ∧ n ≤ Y X) :
    UniformProfile (positiveProfile neg g τ w) w (limitingBoxMass neg g τ) := by
  intro ε hε
  let B := combine neg g τ (fun _ _ => 1)
  let C := densityErrorConstant
  let T := max 1 (B * C / ε)
  have hB : 0 ≤ B := combine_budget_nonneg hτ
  have hC : 0 < C := by unfold C densityErrorConstant; norm_num
  let N := max 16 ⌈Real.exp T⌉₊
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro X hX n hn
  have hX₀ : 16 ≤ X := (le_max_left ..).trans hX
  have hT : T ≤ Real.log (x X) := by
    have he : Real.exp T ≤ x X := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hX))
    exact (Real.le_log_iff_exp_le ((Real.exp_pos T).trans_le he)).mpr he
  have hlog₁ : 1 ≤ Real.log (x X) := (le_max_left ..).trans hT
  have hlog : 0 < Real.log (x X) := by linarith
  by_cases hzero : w X n = 0
  · simp [positiveProfile, hzero, hε.le]
  · obtain ⟨hn₀, hn₁⟩ := hs X hX₀ n hzero
    rw [positiveProfile_eq_combine, mul_comm (limitingBoxMass neg g τ), ← mul_sub, abs_mul,
      abs_of_nonneg (hw X n).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw X n).2).trans ?_
    have hb := combine_error (neg := neg) (g := g) hτ (fun _ j => unitMass g X n j)
      (fun _ j => sliceDensity (clippedBox g.cutoff j) 1) (div_nonneg hC.le hlog.le)
      (fun k hk j => by
        obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
        exact unitMass_close (by omega) (by omega) hX₀ hlog₁ ht ht' hn₀ hn₁ j)
    refine hb.trans ?_
    change B * (C / Real.log (x X)) ≤ ε
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hlog).mpr (by
      have h := (div_le_iff₀ hε).mp ((le_max_right ..).trans hT)
      simpa [mul_comm] using h)

theorem leftPositiveProfile_uniform {τ : Table} (hτ : TableOK τ) :
    UniformProfile (leftPositiveProfile τ) rampLeft (limitingBoxMass false leftLayout τ) :=
  positiveProfile_uniform hτ (by norm_num [leftLayout, Layout.cutoff])
    (by norm_num [leftLayout, Layout.cutoff]) false (fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩)
    (fun _ hX _ hn => rampLeft_support (by omega) hn)

theorem rightPositiveProfile_uniform {τ : Table} (hτ : TableOK τ) :
    UniformProfile (rightPositiveProfile τ) rampRight (limitingBoxMass true rightLayout τ) :=
  positiveProfile_uniform hτ (by norm_num [rightLayout, Layout.cutoff])
    (by norm_num [rightLayout, Layout.cutoff]) true (fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩)
    (fun _ hX _ hn => rampRight_support (by omega) hn)

private theorem unitMass_abs_le {k X n : ℕ} {g : Layout} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hX : 1 < X) (hn : 2 ≤ n) (h₀ : (1 / 8 : ℝ) ≤ movingCutoff g X)
    (h₁ : movingCutoff g X ≤ 2) (j : FineBox k) : |unitMass g X n j| ≤ 128 ^ (7 : ℕ) := by
  rw [unitMass_eq hX hn hk h₀ h₁]
  have hl := clippedBox_bounded h₀ h₁ j
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => sliceDensity (clippedBox (movingCutoff g X) j) (Real.log v / Real.log (x X)))
    (a := (n : ℝ) - 1) (b := n) (C := 128 ^ (7 : ℕ)) (fun v _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sliceDensity_nonneg (fun p hp =>
        ⟨by linarith [(hl p hp).1], (hl p hp).2.1⟩) _)]
      have hs := sliceDensity_le (by norm_num : (0 : ℝ) < 1 / 8) hl (Real.log v / Real.log (x X))
      simp only [clippedBox, List.length_ofFn] at hs
      norm_num at hs
      exact hs.trans (pow_le_pow_right₀ (by norm_num) hk'))
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one, one_mul] using h

private def incrementConstant : ℝ := 128 ^ 7 * 136 * 16

private theorem log_succ_le_inv {v : ℝ} (hv : 0 < v) :
    |Real.log (v + 1) - Real.log v| ≤ 1 / v := by
  have hv' : 0 < v + 1 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv (by linarith))),
    ← Real.log_div hv'.ne' hv.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hv' hv)).trans_eq (by field_simp; ring)

private theorem unitMass_succ_le {k X n : ℕ} {g : Layout} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hX : 16 ≤ X) (hlog : 1 ≤ Real.log (x X)) (hn : X / 8 < n)
    (h₀ : (1 / 8 : ℝ) ≤ movingCutoff g X) (h₁ : movingCutoff g X ≤ 2) (j : FineBox k) :
    |unitMass g X (n + 1) j - unitMass g X n j| ≤ incrementConstant / x X := by
  let l := clippedBox (movingCutoff g X) j
  let f (v : ℝ) := sliceDensity l (Real.log v / Real.log (x X))
  have hl := clippedBox_bounded h₀ h₁ j
  have hlen : l.length = k := List.length_ofFn
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hx₁₆ : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hn₀ : 2 ≤ n := by omega
  have hv₀ : x X / 16 ≤ (n : ℝ) - 1 := by
    have h : x X ≤ 8 * (n : ℝ) := by unfold x; exact_mod_cast (show X ≤ 8 * n by omega)
    linarith
  have hlog₀ : 0 < Real.log (x X) := by linarith
  have hmeas := (sliceDensity_measurable fun p hp => (hl p hp).2.1).comp
    (Real.measurable_log.div_const (Real.log (x X)))
  have hf (v : ℝ) : |f v| ≤ (128 : ℝ) ^ k := by
    calc _ = sliceDensity l (Real.log v / Real.log (x X)) := abs_of_nonneg
          (sliceDensity_nonneg (fun p hp => ⟨by linarith [(hl p hp).1], (hl p hp).2.1⟩) _)
      _ ≤ _ := by
        have he := sliceDensity_le (by norm_num : (0 : ℝ) < 1 / 8) hl (Real.log v / Real.log (x X))
        rw [← hlen]
        norm_num at he
        exact he
  rw [unitMass_eq (by omega) (by omega : 2 ≤ n + 1) hk h₀ h₁,
    unitMass_eq (by omega) hn₀ hk h₀ h₁]
  change |(∫ v in (↑(n + 1 : ℕ) - 1 : ℝ)..((n + 1 : ℕ) : ℝ), f v) -
    ∫ v in ((n : ℝ) - 1)..n, f v| ≤ _
  push_cast
  rw [show (n : ℝ) + 1 - 1 = ((n : ℝ) - 1) + 1 by ring,
    ← intervalIntegral.integral_comp_add_right f 1]
  have hi : IntervalIntegrable f volume ((n : ℝ) - 1) n :=
    DSBox.intervalIntegrable_of_bdd hmeas hf ((n : ℝ) - 1) n
  have hi' : IntervalIntegrable (fun v => f (v + 1)) volume ((n : ℝ) - 1) n :=
    DSBox.intervalIntegrable_of_bdd (hmeas.comp (measurable_id.add_const 1))
    (fun v => hf (v + 1)) ((n : ℝ) - 1) n
  rw [← intervalIntegral.integral_sub hi' hi, ← Real.norm_eq_abs]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v => f (v + 1) - f v)
    (a := (n : ℝ) - 1) (b := n) (C := incrementConstant / x X) (fun v hv => by
      rw [Set.uIoc_of_le (by linarith : (n : ℝ) - 1 ≤ n)] at hv
      have hv' : x X / 16 ≤ v := hv₀.trans hv.1.le
      have hvpos : 0 < v := (div_pos hx (by norm_num : (0 : ℝ) < 16)).trans_le hv'
      let s := Real.log v / Real.log (x X)
      let d := Real.log (v + 1) / Real.log (x X) - s
      have hd : |d| ≤ 16 / x X := by
        dsimp [d, s]
        rw [← sub_div, abs_div, abs_of_pos hlog₀]
        calc _ ≤ (1 / v) / Real.log (x X) := div_le_div_of_nonneg_right (log_succ_le_inv hvpos) hlog₀.le
          _ ≤ 1 / v := (div_le_iff₀ hlog₀).mpr (le_mul_of_one_le_right (by positivity) hlog)
          _ ≤ 1 / (x X / 16) := one_div_le_one_div_of_le (by positivity) hv'
          _ = _ := by ring
      have he := sliceDensity_translation_error (by norm_num : (0 : ℝ) < 1 / 8)
        (by rwa [hlen]) hl s d
      rw [show s + d = Real.log (v + 1) / Real.log (x X) by dsimp [d]; ring, hlen] at he
      norm_num at he
      rw [Real.norm_eq_abs]
      refine he.trans ?_
      have hp : (128 : ℝ) ^ (k - 1) ≤ 128 ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ (128 : ℝ) ^ 7 * 136 * (16 / x X) := by gcongr
        _ = _ := by unfold incrementConstant; ring)
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one, one_mul] using hh

/-- The profile has bounded variation across both shoulders, including the jump from zero
at the first integer in its support. -/
theorem positiveProfile_regular {g : Layout} {τ : Table} (hτ : TableOK τ)
    (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (neg : Bool) {w : DSWeight}
    (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1)
    (hs : ∀ X, 16 ≤ X → ∀ n, w X n ≠ 0 → X / 8 < n ∧ n ≤ Y X)
    (hvar : ∀ X, 16 ≤ X → (∑ n ∈ Icc 1 (Y X), |w X (n + 1) - w X n|) ≤ 2) :
    ProfileRegular (positiveProfile neg g τ w) := by
  let B := combine neg g τ (fun _ _ => 1)
  let A : ℝ := B * 128 ^ 7
  let C := B * incrementConstant
  have hB : 0 ≤ B := combine_budget_nonneg hτ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C, incrementConstant]; positivity
  refine ⟨1 + 2 * A + 2 * C, by linarith, max 16 ⌈Real.exp 1⌉₊, by omega, ?_⟩
  intro X hX
  have hX₁₆ : 16 ≤ X := (le_max_left ..).trans hX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hlog : 1 ≤ Real.log (x X) := (Real.le_log_iff_exp_le hx).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hX)))
  have hlog₀ : 0 < Real.log (x X) := by linarith
  obtain ⟨hcut₀, hcut₁⟩ := movingCutoff_close (by omega : 1 < X) (by linarith : 0 < g.cutoff)
  have hb₀ : (1 / 8 : ℝ) ≤ movingCutoff g X := ht.le.trans hcut₀
  have hb₁ : movingCutoff g X ≤ 2 := by
    have he : (g.cutoff + 1) / Real.log (x X) ≤ g.cutoff + 1 := (div_le_iff₀ hlog₀).mpr
      (le_mul_of_one_le_right (by linarith) hlog)
    linarith
  let V (n : ℕ) := combine neg g τ (fun _ j => unitMass g X n j)
  have hvAbs (n : ℕ) (hn : w X n ≠ 0) : |V n| ≤ A := by
    have hn₂ : 2 ≤ n := by have := (hs X hX₁₆ n hn).1; omega
    have he := combine_error (neg := neg) (g := g) hτ (fun _ j => unitMass g X n j) (fun _ _ => 0)
      (E := 128 ^ 7) (by positivity)
      (fun k hk j => by
        obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
        simpa using unitMass_abs_le (by omega) (by omega) (by omega) hn₂ hb₀ hb₁ j)
    simpa [V, A, B, combine] using he
  have hvInc (n : ℕ) (hn : w X n ≠ 0) : |V (n + 1) - V n| ≤ C / x X := by
    have he := combine_error (neg := neg) (g := g) hτ (fun _ j => unitMass g X (n + 1) j) (fun _ j => unitMass g X n j)
      (show 0 ≤ incrementConstant / x X by unfold incrementConstant; positivity)
      (fun k hk j => by
        obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
        exact unitMass_succ_le (by omega) (by omega) hX₁₆ hlog (hs X hX₁₆ n hn).1 hb₀ hb₁ j)
    simpa only [V, C, B, mul_div_assoc] using he
  refine ⟨fun n _ => ⟨positiveProfile_nonneg (by linarith) hτ neg (fun X n => (hw X n).1) (by omega) n, ?_⟩, ?_⟩
  · rw [positiveProfile_eq_combine]
    change w X n * V n ≤ _
    by_cases hn : w X n = 0
    · rw [hn, zero_mul]
      linarith
    · calc _ ≤ w X n * |V n| := mul_le_mul_of_nonneg_left (le_abs_self _) (hw X n).1
        _ ≤ A := (mul_le_of_le_one_left (abs_nonneg _) (hw X n).2).trans (hvAbs n hn)
        _ ≤ _ := by linarith
  · have hpt (n : ℕ) : |w X (n + 1) * V (n + 1) - w X n * V n| ≤
        A * |w X (n + 1) - w X n| + C / x X := by
      by_cases hn : w X n = 0
      · by_cases hn' : w X (n + 1) = 0
        · simp [hn, hn', div_nonneg hC hx.le]
        · rw [hn, zero_mul, sub_zero, sub_zero, abs_mul, mul_comm (|w X (n + 1)|)]
          exact (mul_le_mul_of_nonneg_right (hvAbs _ hn') (abs_nonneg _)).trans
            (le_add_of_nonneg_right (div_nonneg hC hx.le))
      · rw [show w X (n + 1) * V (n + 1) - w X n * V n =
          V n * (w X (n + 1) - w X n) + w X (n + 1) * (V (n + 1) - V n) by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hvAbs n hn) (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (hw X (n + 1)).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hw X (n + 1)).2).trans (hvInc n hn)
    simp only [positiveProfile_eq_combine]
    calc _ ≤ ∑ n ∈ Icc 1 (Y X), (A * |w X (n + 1) - w X n| + C / x X) := sum_le_sum fun n _ => hpt n
      _ = A * (∑ n ∈ Icc 1 (Y X), |w X (n + 1) - w X n|) + 2 * C := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc]
        simp [Y, x]
        field_simp [(show (X : ℝ) ≠ 0 from hx.ne')]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (hvar X hX₁₆) hA]

theorem leftPositiveProfile_regular {τ : Table} (hτ : TableOK τ) : ProfileRegular (leftPositiveProfile τ) :=
  positiveProfile_regular hτ (by norm_num [leftLayout, Layout.cutoff])
    (by norm_num [leftLayout, Layout.cutoff]) false (fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩)
    (fun _ hX _ hn => rampLeft_support (by omega) hn) (fun _ hX => rampLeft_variation (by omega))

theorem rightPositiveProfile_regular {τ : Table} (hτ : TableOK τ) : ProfileRegular (rightPositiveProfile τ) :=
  positiveProfile_regular hτ (by norm_num [rightLayout, Layout.cutoff])
    (by norm_num [rightLayout, Layout.cutoff]) true (fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩)
    (fun _ hX _ hn => rampRight_support (by omega) hn) (fun _ hX => rampRight_variation (by omega))

theorem leftPositiveProfile_mass {τ : Table} (hτ : TableOK τ) (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => (∑ n ∈ Icc 1 (Y X), leftPositiveProfile τ X n) ≤
      (gamma * limitingBoxMass false leftLayout τ / 4 + η) * x X :=
  left_profile_mass (limitingBoxMass_nonneg (by norm_num [leftLayout, Layout.cutoff]) hτ false)
    (leftPositiveProfile_uniform hτ) η hη

theorem rightPositiveProfile_mass {τ : Table} (hτ : TableOK τ) (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => (∑ n ∈ Icc 1 (Y X), rightPositiveProfile τ X n) ≤
      ((1 / 2 + 1 / 131072) * limitingBoxMass true rightLayout τ + η) * x X :=
  right_profile_mass (limitingBoxMass_nonneg (by norm_num [rightLayout, Layout.cutoff]) hτ true)
    (rightPositiveProfile_uniform hτ) η hη

end

end Goldbach.DS5Profile
