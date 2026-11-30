import Conjectures.Cuts.Taskef49875a7ee0c65bd7013275
import Conjectures.Cuts.Task75a92d36732d0daee7a8d532

/-! The finite-band estimate and weighted Mertens transfer adapt the verified
community proof in Taskef49875a7ee0c65bd7013275 (Apache-2.0). Above height 1024
we use the zero-free region in Task75a92d36732d0daee7a8d532. -/
noncomputable section

namespace MertensStrongBand
open Real Finset MertensCountedBand MertensWeightedSecant

def bandDenQ (n : ℕ) : ℚ :=
  if 80 ≤ n then max 2 ((636 / 100) * (logCapQ n - 24 / 10)) else MertensOffsetBand.bandDenQ n

def weightQ (K : ℕ) (n : ℕ) : ℚ := countCapQ n*(MertensOffsetBand.decayQ K (bandDenQ n)+onWeightQ)/2

noncomputable def off (K : ℕ) (n : ℕ) : ℝ := MertensOffsetBand.decayQ K (bandDenQ n)
noncomputable def weight (K : ℕ) (n : ℕ) : ℝ := weightQ K n

theorem weight_eq (K n : ℕ) : weight K n = countCap n*(off K n+onWeight)/2 := by
  simp [weight,weightQ,countCap,off,onWeight]

theorem high_den (n : ℕ) (hn : 80 ≤ n) : (bandDenQ n : ℝ) =
    max 2 ((636 / 100) * (logCap n - 24 / 10)) := by
  simp [bandDenQ,hn,logCap] <;> norm_num

private def rounded (q : ℚ) : ℚ := (⌈q*10^25⌉ : ℤ)/(10^25 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_mass :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 1500 n)) ≤ (24/10^13 : ℚ) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_slope :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 1500 n * min (upperQ n) (20000000/27))) ≤
      (1549/10^9 : ℚ) := by
  decide +kernel

theorem mass_sum : (∑ n ∈ Finset.Ico 16 800, weight 1500 n) ≤ (2.4e-12 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 1500 n))).trans rounded_mass
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 1500 n:ℝ)) ≤ _
  convert hr using 1 <;> norm_num

theorem slope_sum :
    (∑ n ∈ Finset.Ico 16 800, weight 1500 n * min (upper n) (2/2.7e-6)) ≤ (1.549e-6 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 1500 n * min (upperQ n) (20000000/27)))).trans rounded_slope
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 1500 n:ℝ)*min (upperQ n:ℝ) (2/2.7e-6)) ≤ _
  convert hr using 1 <;> norm_num

private theorem on_bound {x b : ℝ} (hx : 0 < x) (hL : 1500 ≤ log x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ onWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0≤log x by linarith)
  have h : log x*(b-1) ≤ -(1000*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,onWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg,show 1000*log 2=(1000:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

private theorem off_bound {x : ℝ} (hx : 0 < x) (hL : 1500 ≤ log x) (n : ℕ)
    (z : ℂ) (ha : 0 < z.re) (hb : z.re < 1) (hz : riemannZeta z = 0)
    (hlo : grid n < |z.im|) (hi : |z.im| ≤ upper n) : x^(z.re-1) ≤ off 1500 n := by
  have h₀ := zero_height_four z ⟨ha,hb,hz⟩
  have hlog := (log_le_log (by linarith : 0 < |z.im|) hi).trans (log_upper_le n)
  by_cases hn : 80 ≤ n
  · have hgrid : (1000 : ℝ) ≤ grid n := by
      calc
        1000 ≤ grid 80 := by norm_num [grid_eq]
        _ ≤ grid n := grid_mono hn
    have ht : (1000 : ℝ) ≤ |z.im| := hgrid.trans hlo.le
    have hxi := Task75a92d36Impl.ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero ha hb hz
    have gap := Task75a92d36Impl.ZfrModA.zeta_zero_free_region_high hxi ht
    have h4 := log_le_log (by norm_num : (0:ℝ) < (2:ℝ)^4)
      (show (2:ℝ)^4 ≤ |z.im| by norm_num at ht ⊢; linarith)
    rw [log_pow] at h4
    norm_num at h4
    have hp : 0 < (636/100:ℝ)*(log |z.im|-24/10) := by
      apply mul_pos (by norm_num)
      rw [Real.log_abs]
      linarith only [h4,log_two_gt_d9]
    have hden : (636/100:ℝ)*(log |z.im|-24/10) ≤ (bandDenQ n:ℝ) := by
      rw [high_den n hn]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog _) (by norm_num)).trans (le_max_right _ _)
    have hd : 0 < bandDenQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
    apply MertensOffsetBand.power_decay hx 1500 hL (bandDenQ n) hd
    linarith only [gap,one_div_le_one_div_of_le hp hden]
  · have he : bandDenQ n = MertensOffsetBand.bandDenQ n := by simp [bandDenQ,hn]
    have hden : max 2 (9.7*(log |z.im|-1.43)) ≤ (bandDenQ n:ℝ) := by
      rw [he]; change _ ≤ MertensOffsetBand.bandDen n
      rw [MertensOffsetBand.bandDen_eq]; gcongr
    have hp : 0 < max 2 (9.7*(log |z.im|-1.43)) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hd : 0 < bandDenQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
    apply MertensOffsetBand.power_decay hx 1500 hL (bandDenQ n) hd
    exact (MertensStechkin.zeta_region_offset ha hb hz).trans
      (sub_le_sub_left (one_div_le_one_div_of_le hp hden) 1)

private theorem sum_majorant {x : ℝ} (hx : 0 < x) (hL : 1500 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) (f : ℂ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ n ∈ Finset.Ico 16 800, 0 ≤ B n)
    (hle : ∀ n ∈ Finset.Ico 16 800, ∀ z ∈ band Z (grid n) (upper n), f z ≤ B n) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      ∑ n ∈ Finset.Ico 16 800, weight 1500 n*B n := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply sum_bands Z grid _ _ (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n :=
    Finset.mem_filter.mp hz
  have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
  have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
    exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
  have hc' : ∑ z∈F, ordinateMass z ≤ countCap n := by
    rw [countCap_eq]
    exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
  have hp := paired_band_bound Z hZ (grid n) (upper n) x (off 1500 n) onWeight
    (fun z hz => off_bound hx hL n z (crit (mem hz).1).1 (crit (mem hz).1).2.1
      (crit (mem hz).1).2.2 (mem hz).2.1 (mem hz).2.2)
    (fun _ _ hβ => on_bound hx hL hβ)
  have hcoef : 0 ≤ (off 1500 n+onWeight)/2 := by
    dsimp [off,MertensOffsetBand.decayQ,onWeight,onWeightQ]
    positivity
  have hmass : ∑ z∈F, ordinateMass z*x^(z.re-1) ≤ weight 1500 n := by
    rw [weight_eq]
    apply hp.trans
    have hm := mul_le_mul_of_nonneg_left hc' hcoef
    linarith only [hm]
  calc
    _ ≤ ∑ z∈F, (ordinateMass z*x^(z.re-1))*B n := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hle n hn z hz) (by unfold ordinateMass; positivity)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass (hB n hn)

theorem counted_spectrum {x : ℝ} (hx : 0<x) (hL : 1500 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z∈Z, ordinateMass z*x^(z.re-1)) ≤ 2.4e-12 ∧
    (∑ z∈Z, ordinateMass z*x^(z.re-1)*min |z.im| (2/2.7e-6)) ≤ 1.549e-6 := by
  constructor
  · have h := sum_majorant hx hL Z hZ (fun _ => 1) (fun _ => 1)
      (fun _ _ => by norm_num) (fun _ _ _ _ => le_rfl)
    simp only [mul_one] at h
    exact h.trans mass_sum
  · exact (sum_majorant hx hL Z hZ (fun z => min |z.im| (2/2.7e-6))
      (fun n => min (upper n) (2/2.7e-6))
      (fun n hn => le_min (by linarith only [grid_ge_four hn,grid_le_upper n]) (by norm_num))
      (fun _ _ _ hz => min_le_min_right _ (Finset.mem_filter.mp hz).2.2)).trans slope_sum

theorem strict_mertens1500 {x : ℝ} (hx : 0 < x) (hL : 1500 ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
       ∑' p : Nat.Primes, (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
       2964e-9 / log x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / p := by
  apply MertensRefinedBand.strict_of_spectrum (K := 1500) (by norm_num) _ hx hL
  intro t ht hLt _ Z hZ
  have h := counted_spectrum ht hLt Z hZ
  exact ⟨h.1,h.2.trans (by norm_num)⟩


end MertensStrongBand

theorem Conjectures.Cuts.Taskffdf90e0d72f0b8ab84c9056 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), Real.exp (100 : ℝ) < ↑x2 → x2 ≤ ⌈Real.exp (3000 : ℝ)⌉₊ → (1500 : ℝ) ≤ Real.log ↑x2 → Real.log (1500 : ℝ) ≤ Real.log (Real.log ↑x2) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x7 ∈ Finset.range x2 with Nat.Prime x7, (1 : ℝ) / ↑x7) := by
  dsimp only
  intro n hx _ hlog _
  simpa only [Nat.ceil_natCast] using MertensStrongBand.strict_mertens1500 ((Real.exp_pos 100).trans hx) hlog
