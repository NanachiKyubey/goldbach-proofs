import GBLinnikShortAxisActualShape

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikShortAxisFirstConditional
open GBLinnikShortAxisActualShape GBLinnikActualGuardTransport GBLinnikDirectionMomentLink
open GBLinnikTransfer GBLinnikWeights GBLinnikSlabs GBLinnikPolygon.Batch
open GBLinnikPolygon.Enclosure GBLinnikPolygon.Rational GBLinnikOverlayFinalGateway
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikMajorAnalyticCompactRowsCharge

theorem rawCos_periodic (s : ℕ) : Function.Periodic (rawCos s) 1 := by
  intro x
  unfold rawCos
  rw [cos_phase_fract, cos_phase_fract ((2:ℝ)^s*x)]
  have h : (2:ℝ)^s*(x+1) = (2:ℝ)^s*x+(((2:ℤ)^s:ℤ):ℝ) := by push_cast; ring
  rw [h,Int.fract_add_intCast]

theorem axisSignal_periodic (last : ℚ) (s : ℕ) (cs : List ℚ) :
    Function.Periodic (axisSignal last s cs) 1 := by
  intro x
  induction cs generalizing s with
  | nil => simp only [axisSignal,rawCos_periodic s x]
  | cons a cs ih => simp only [axisSignal,rawCos_periodic s x,ih]

set_option maxHeartbeats 0 in
theorem first_axis_data :
    (layer71_0[0]!.hs (0:Fin 28)).a = 1 ∧
    (layer71_0[0]!.hs (0:Fin 28)).b = 0 ∧
    (layer71_0[0]!.hs (0:Fin 28)).c = (84293/100000:ℚ) ∧
    (25817/20000000000000000000:ℚ) ≤ certified71_0.eps[0]! * probabilityWeightQ 0 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem first_actual_tail {N : ℕ} {p : Record × Item} {a : Cap}
    (hK : slab N = 71) (hA : a.L = 71) (hcap : lookupCap p.1.cell = some a)
    (hL : 0≤exactDelta p.2 N/(N:ℝ)) (hL' : exactDelta p.2 N/(N:ℝ)≤1)
    (hn : firstAxisTotal ≤ 27033780573442160934969300477903580419817974445218) :
    (volume (domain N p ∩ directionBad N layer71_0[0]! 0)).toReal ≤
      (certified71_0.eps[0]!:ℝ)*probabilityWeight 0 := by
  let L := exactDelta p.2 N/(N:ℝ)
  let g := axisSignal (29/60) 1 firstAxisCoeffs
  let T : ℝ := (29/20)*69
  let U : ℝ := 27033780573442160934969300477903580419817974445218 / ((2:ℝ)^80 * (2:ℝ)^12)
  obtain ⟨h1,h0,hC,hBound⟩ := first_axis_data
  have hT : 0<T := by norm_num [T]
  have hEq (x : ℝ) : T * directionValue N layer71_0[0]! 0 x = g x := by
    have hh := actual_projection N layer71_0[0]! 0 x (by omega)
    rw [hK] at hh
    simp only [RH.real, h1,h0,Rat.cast_one,Rat.cast_zero,Nat.reduceSub,Nat.cast_ofNat] at hh
    change T * directionValue N layer71_0[0]! 0 x = axisSignal (29/60) 1 firstAxisCoeffs x
    rw [axis_first_signal,←hh]
    dsimp [T,g]
    ring
  have hcon : Continuous (fun x => Real.exp (g x)) :=
    Real.continuous_exp.comp (axisSignal_cont _ _ _)
  have hper : Function.Periodic (fun x => Real.exp (g x)) 1 := by
    intro x
    dsimp [g]
    rw [axisSignal_periodic]
  have hRet : ∀ x∈guardUnit N p, ∀ k≤36, ¬extremeCylinder 35 (Int.fract ((2:ℝ)^k*x)) := by
    intro x hx k hk
    have hg := guards_on_unit hcap hx (k:=k) (by rw [hA]; simp [count]; omega)
    simpa [hA,bits] using hg
  have hc (b : ℚ) (hb : b ∈ firstAxisCoeffs) : 0 ≤ b ∧ b ≤ 29/20 := by
    simp [firstAxisCoeffs] at hb
    rcases hb with (rfl|rfl|rfl|rfl) <;> norm_num
  have h := axisRestrictedIntegral_bound firstAxisCoeffs (29/60) hc (by norm_num)
    (guardUnit_meas N p) (fun _ hx => hx.2) hRet
  rw [firstAxis_integer_input_match.1, firstAxis_integer_input_match.2, ← firstAxisTotal_eq_schedule] at h
  have hn' : (firstAxisTotal:ℝ) ≤ 27033780573442160934969300477903580419817974445218 := by exact_mod_cast hn
  have hB : (∫ x in guardUnit N p, Real.exp (g x))≤U := by
    have h₂ := h.trans (div_le_div_of_nonneg_right hn' (by positivity))
    simpa only [show (axisScale:ℝ)=(2:ℝ)^80 by norm_num [axisScale],U,g] using h₂
  apply direction_probability_of_moment N layer71_0[0]! 0 L (excluded N p) T U
    (certified71_0.eps[0]!:ℝ) hT
  · simp_rw [hEq]
    change (∫ x in domain N p, Real.exp (g x)) ≤ U
    rw [←guardUnit_integral hL hL' hcon hper]
    exact hB
  · simp only [RH.real,hC]
    have he := (Rat.cast_le (K:=ℝ)).mpr hBound
    push_cast at he
    have hScalar : -(T)*(↑(84293/100000:ℚ):ℝ) = -((29/20:ℝ)*(84293/100000)*69) := by
      dsimp [T]
      norm_num
    rw [hScalar]
    exact firstAxis_numeric_chernoff.trans he

#print axioms first_actual_tail
end GBLinnikShortAxisFirstConditional
