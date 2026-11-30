import GBLinnikActualGuardTransport
import GBLinnikTransferAxisAnalytic

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikShortAxisActualShape
open GBLinnikActualGuardTransport GBLinnikDirectionMomentLink GBLinnikTransfer
open GBLinnikWeights GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikPolygon.Enclosure
open GBLinnikPolygon.Rational GBLinnikOverlayFinalGateway
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikMajorAnalyticCompactRowsCharge

set_option maxHeartbeats 2000000 in
theorem coeffSum (last : ℚ) (s : ℕ) (cs : List ℚ) (x : ℝ) :
    axisSignal last s cs x =
      ∑ i : Fin ((cs++[last]).length), (((cs++[last])[i.val]! : ℚ):ℝ)*rawCos (s+i.val) x := by
  induction cs generalizing s with
  | nil => simp [axisSignal,Fin.sum_univ_one]
  | cons a cs ih =>
    simp only [axisSignal,List.cons_append,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,
      List.getElem!_cons_zero,add_zero]
    rw [ih (s+1)]
    apply congrArg (fun y : ℝ => (a:ℝ)*rawCos s x+y)
    apply Finset.sum_congr rfl
    intro i hi
    simp [Fin.val_succ,List.getElem!_cons_succ,add_assoc,add_comm,add_left_comm]

def wQ (K m : ℕ) : ℚ := if m=1 ∨ m=K then 1/3 else if m=2 ∨ m+1=K then 2/3 else 1

theorem wQ_cast (K m : ℕ) : (wQ K m:ℝ)=wf K m := by
  unfold wQ wf
  split_ifs <;> norm_num

set_option maxHeartbeats 0 in
theorem first_coeffs : ∀ i : Fin 71,
    ((firstAxisCoeffs ++ [29/60])[i.val]!:ℚ) = (29/20:ℚ)*wQ 71 (i.val+1) := by
  decide +kernel

theorem axis_first_signal (x : ℝ) : axisSignal (29/60) 1 firstAxisCoeffs x =
    (29/20:ℝ)*signal 71 1 0 x := by
  rw [coeffSum]
  unfold signal
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := congrArg (fun a : ℚ => (a:ℝ)) (first_coeffs i)
  push_cast at he
  rw [wQ_cast] at he
  rw [he]
  unfold rawCos dirProj
  rw [cos_phase_fract]
  rw [show 1+i.val=i.val+1 by omega]
  ring

#print axioms axis_first_signal
end GBLinnikShortAxisActualShape
