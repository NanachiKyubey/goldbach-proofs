import GBLinnikMajorAnalyticCompactGeometryCompleteModel
import GBLinnikFullShiftLoss
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Finset Complex
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikSlabs
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactPrimePower (wave_conj)
open GBLinnikMajorAnalyticCompactTwins
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open LinnikMajorIndex
noncomputable section

lemma wave_period_one (n : ℤ) : Function.Periodic (wave n) 1 := by
  intro x
  rw [wave_add_arg]
  have h : wave n 1=1 := by
    unfold wave
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I n using 1
    congr 1
    ring
  rw [h,mul_one]

lemma shift_period_one (L : ℕ) : Function.Periodic (shiftSpectrum L) 1 := by
  intro x
  unfold shiftSpectrum GBLinnikCircle.spectrum
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_period_one]

lemma shift_half (L : ℕ) (x : ℝ) : shiftSpectrum L (x+1/2)=shiftSpectrum L x := by
  unfold shiftSpectrum GBLinnikCircle.spectrum
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_add_arg]
  have h : wave ((2^(i.val+1):ℕ):ℤ) (1/2)=1 := by
    unfold wave
    have he : (2^(i.val+1):ℕ)=2*2^i.val := by rw [pow_succ,mul_comm]
    rw [he]
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I ((2^i.val:ℕ):ℤ) using 1
    congr 1
    push_cast
    ring
  rw [h,mul_one]

lemma model_on_reflection {N : ℕ} (hN : 0<N) (β : ℝ) :
    modelSpectrum N β = ∑ n ∈ Ico 1 N,(GBLinnikMajor.modelWeight N n:ℂ)*wave (n:ℤ) β := by
  have hR : range N=insert 0 (Ico 1 N) := by ext a; simp only [mem_range,mem_insert,mem_Ico]; omega
  unfold modelSpectrum GBLinnikCircle.spectrum
  rw [hR,sum_insert (by simp)]
  simp [modelWeight_zero]

lemma discreteMain_model {N : ℕ} (hN : 0<N) (β : ℝ) :
    discreteMain N β=modelSpectrum N β := by
  rw [modelSpectrum_eq N hN]
  unfold discreteMain primeSpectrum GBLinnikCircle.spectrum
  have he : Ico 1 (N+1) = (range N).image Nat.succ := by
    ext n
    simp only [mem_Ico,mem_image,mem_range,Nat.succ_eq_add_one]
    constructor
    · intro h
      exact ⟨n-1,by omega,by omega⟩
    · rintro ⟨a,ha,rfl⟩
      omega
  rw [he,Finset.sum_image (fun a _ b _ hh => Nat.succ_injective hh)]
  apply Finset.sum_congr rfl
  intro n _
  simp [GBLinnikCircle.sineCoeff,Nat.succ_eq_add_one]

lemma reflectedWeight {N : ℕ} (hN : 0<N) {n : ℕ} (hn : n≤N) :
    GBLinnikMajor.modelWeight N (N-n)=GBLinnikMajor.modelWeight N n := by
  unfold GBLinnikMajor.modelWeight
  have hN' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_sub hn,show Real.pi*((N:ℝ)-n)/N=Real.pi-Real.pi*(n:ℝ)/N by field_simp]
  rw [Real.sin_pi_sub]

lemma exact_model_phase {N : ℕ} (hN : 0<N) (β : ℝ) :
    (modelSpectrum N β)^2 * wave (-(N:ℤ)) β = (‖modelSpectrum N β‖^2:ℝ) := by
  have hconj : (starRingEnd ℂ) (modelSpectrum N β) = wave (-(N:ℤ)) β*modelSpectrum N β := by
    rw [model_on_reflection hN, map_sum,Finset.mul_sum]
    apply Finset.sum_bij (fun n _ => N-n)
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1,h2⟩
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · intro a ha b hb he
      have ha' := (Finset.mem_Ico.mp ha).2
      have hb' := (Finset.mem_Ico.mp hb).2
      omega
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1,h2⟩
      exact ⟨N-n,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro n hn
      have hh := (Finset.mem_Ico.mp hn).2.le
      rw [map_mul,Complex.conj_ofReal,wave_conj,reflectedWeight hN hh,mul_left_comm,←wave_add]
      congr 2
      rw [Nat.cast_sub hh]
      ring
  calc
    _ = modelSpectrum N β*(starRingEnd ℂ) (modelSpectrum N β) := by rw [hconj]; ring
    _ = _ := by rw [Complex.mul_conj']; norm_cast

lemma model_period_one (N : ℕ) : Function.Periodic (modelSpectrum N) 1 := by
  intro x
  unfold modelSpectrum GBLinnikCircle.spectrum
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_period_one]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.exact_model_phase
