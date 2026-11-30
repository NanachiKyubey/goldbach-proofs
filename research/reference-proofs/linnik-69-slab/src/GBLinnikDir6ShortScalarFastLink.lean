import GBLinnikDir6ShortReal
import GBLinnikDir6HighLink

open Set MeasureTheory Finset
namespace GBLinnikDir6ShortCore
open GBLinnikTransfer GBLinnikGateFree GBLinnikSlabs
open GBLinnikDir6 (OscSpec readSpec cmp coefficient)
open GBLinnikDirectionMomentLink GBLinnikPolygon.Batch
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual

def ScalarWitness {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U A : ℕ) : Prop :=
  0≤b.eps[j]! ∧ cmp U A (tiltOf q*((L-2:ℕ):ℚ)*(b.layers[j]!.hs dir).c) b.eps[j]!
instance {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U A : ℕ) :
    Decidable (ScalarWitness b L j q U A) := by unfold ScalarWitness; infer_instance

def FastScalarOK {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ) : Prop :=
  ∃ A : ℕ, ScalarWitness b L j q U A

theorem scalar_fast_sound {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) (U : ℕ)
    (h : FastScalarOK b L j q U) :
    (U:ℝ)*Real.exp (-((tiltOf q:ℝ)*((L-2:ℕ):ℝ)*(b.layers[j]!.hs dir).real.c))
      ≤ (b.eps[j]!:ℝ)*probabilityWeight dir := by
  obtain ⟨A,he,hc⟩ := h
  have hh := coefficient he hc
  push_cast at hh
  exact hh

theorem probability_fast {N : ℕ} (M K : ℕ) (q : Fin 4) (U : ℕ) (hM : 12 ≤ M)
    {z : Record×Item} {v : Cap} {i : Fin 104}
    (hL : 4≤slab N) (hCap : lookupCap z.1.cell=some v)
    (hBits : bits v.L=M) (hCount : K<count v.L)
    (hδ : 0≤exactDelta z.2 N/(N:ℝ)) (hδ1 : exactDelta z.2 N/(N:ℝ)≤1)
    (w : List ℕ) (b' : CertifiedCase i) (j : ℕ)
    (hl : w.length=4096) (hc : cap 11 a b (tiltOf q/3) w)
    (hn : (∑ k ∈ range (2^12), guardedSchedule
        (runRows 12 M K 1 ((cs (slab N) (tiltOf q) w).map (fun e v => (readSpec e v:ℝ)/scale)))
        (fun v => (2:ℝ)*readSpec (last (tiltOf q) w) v) (runInit 12 k)) / (4096*scale) ≤ (U:ℝ))
    (hs : FastScalarOK b' (slab N) j q U) :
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
  · simpa only [neg_mul] using scalar_fast_sound b' (slab N) j q U hs

end GBLinnikDir6ShortCore
#print axioms GBLinnikDir6ShortCore.probability_fast
