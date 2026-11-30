import GBLinnikDir6ShortCore
import GBLinnikGuardedMomentReal

open Set MeasureTheory Finset
namespace GBLinnikDir6ShortCore
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikSlabs
open GBLinnikDir6 (OscSpec readSpec guardedSignal guardedIntegral_bound)
open GBLinnikShortDirection (wfQ cast_wfQ)
open GBLinnikDirectionMomentLink GBLinnikPolygon.Batch
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual

set_option maxRecDepth 12000 in
theorem moment_real {N : ℕ} (M K : ℕ) (tilt : ℚ) (hM : 12 ≤ M) {z : Record×Item} {v : Cap}
    (hL : 4≤slab N) (hCap : lookupCap z.1.cell=some v)
    (hBits : bits v.L=M) (hCount : K<count v.L)
    (hδ : 0≤exactDelta z.2 N/(N:ℝ)) (hδ1 : exactDelta z.2 N/(N:ℝ)≤1)
    (w : List ℕ) (r : Layer) (hl : w.length=4096) (hc : cap 11 a b (tilt/3) w)
    :
    (∫ x in domain N z, Real.exp (((tilt:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r dir x)) ≤ (∑ k ∈ range (2^12), guardedSchedule
        (runRows 12 M K 1 ((cs (slab N) tilt w).map (fun e v => (readSpec e v:ℝ)/scale)))
        (fun v => (2:ℝ)*readSpec (last tilt w) v) (runInit 12 k)) / (4096*scale) := by
  let g := fun x => Real.exp (((tilt:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r dir x)
  change (∫ x in domain N z,g x) ≤ _
  have hG : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (directionValue_cont N r dir))
  have hP : Function.Periodic g 1 := by
    intro x
    unfold g directionValue
    rw [GBLinnikMajorAnalyticCompactGeometryPull.shift_period_one]
  rw [←guardUnit_integral hδ hδ1 hG hP]
  have hh := GBLinnikGuardedMomentReal.guardedIntegral_real (B:=11) (M:=M) (K:=K) (p:=a) (q:=b) (E:=guardUnit N z)
    (cs (slab N) tilt w) (last tilt w) hM (caps (slab N) tilt hl hc).1 (caps (slab N) tilt hl hc).2 (guardUnit_meas N z)
    (fun _ hx => hx.2) (fun x hx k hk => hBits ▸ guards_on_unit hCap hx (hk.trans_lt hCount))
  simp_rw [signal_actual hL tilt w r] at hh
  norm_num only [show (2:ℝ)^(11+1)=4096 by norm_num] at hh
  exact hh
theorem probability_real {N : ℕ} (M K : ℕ) (q : Fin 4) (U : ℕ) (hM : 12 ≤ M)
    {z : Record×Item} {v : Cap} {i : Fin 104}
    (hL : 4≤slab N) (hCap : lookupCap z.1.cell=some v)
    (hBits : bits v.L=M) (hCount : K<count v.L)
    (hδ : 0≤exactDelta z.2 N/(N:ℝ)) (hδ1 : exactDelta z.2 N/(N:ℝ)≤1)
    (w : List ℕ) (b' : CertifiedCase i) (j : ℕ)
    (hl : w.length=4096) (hc : cap 11 a b (tiltOf q/3) w)
    (hn : (∑ k ∈ range (2^12), guardedSchedule
        (runRows 12 M K 1 ((cs (slab N) (tiltOf q) w).map (fun e v => (readSpec e v:ℝ)/scale)))
        (fun v => (2:ℝ)*readSpec (last (tiltOf q) w) v) (runInit 12 k)) / (4096*scale) ≤ (U:ℝ))
    (hs : ScalarOK b' (slab N) j q U) :
    (volume (domain N z ∩ directionBad N b'.layers[j]! dir)).toReal ≤
      (b'.eps[j]!:ℝ)*probabilityWeight dir := by
  let A := exactDelta z.2 N/(N:ℝ)
  change (volume ((Ioc (-A) (1-A) \ GBLinnikOverlayFinalGateway.excluded N z) ∩
      directionBad N b'.layers[j]! dir)).toReal ≤ _
  have ht : 0<(tiltOf q:ℝ) := by exact_mod_cast tiltOf_pos q
  have hP : 0<((slab N-2:ℕ):ℝ) := by exact_mod_cast (show 0<slab N-2 by omega)
  apply direction_probability_of_moment _ _ _ _ _ ((tiltOf q:ℝ)*((slab N-2:ℕ):ℝ)) (U:ℝ) _
    (mul_pos ht hP)
  · exact (moment_real M K (tiltOf q) hM hL hCap hBits hCount hδ hδ1 w b'.layers[j]! hl hc).trans hn
  · simpa only [neg_mul] using scalar_sound b' (slab N) j q U hs

end GBLinnikDir6ShortCore

