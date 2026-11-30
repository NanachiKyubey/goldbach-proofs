import GBLinnikShortQ0Shape
import GBLinnikShortQ0Scalar
import GBLinnikShortAxisFirstConditional

open Set MeasureTheory
noncomputable section
namespace GBLinnikShortQ0Gateway
open GBLinnikTransfer GBLinnikShortQ0Shape GBLinnikShortQ0Scalar
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikPolygon.Rational
open GBLinnikActualGuardTransport GBLinnikOverlayFinalGateway
open GBLinnikTableArithmetic GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikShortAxisFirstConditional

/-- This physical consumer works on either the guarded short cells or the
full-circle unguarded high envelope. Its only numerical inputs are a rational
moment upper bound and a rational scalar comparison. -/
theorem actual_from_moment {N : ℕ} {p : Record × Item} (r : Layer)
    (hK : 4≤slab N) (hL : 0≤exactDelta p.2 N/(N:ℝ)) (hL' : exactDelta p.2 N/(N:ℝ)≤1)
    {t u ε : ℚ} (ht : 0<t)
    (he : 0≤ε*probabilityWeightQ 0)
    (hx : 0≤t*((slab N-2:ℕ):ℚ)*(r.hs (0:Fin 28)).c)
    (hn : u≤ε*probabilityWeightQ 0*expLo (t*((slab N-2:ℕ):ℚ)*(r.hs (0:Fin 28)).c))
    (hm : (∫ x in guardUnit N p, Real.exp (axisSignal (t/3) 1 (coeffs (slab N) t) x))≤(u:ℝ)) :
    (volume (domain N p ∩ directionBad N r 0)).toReal ≤ (ε:ℝ)*probabilityWeight 0 := by
  let L := exactDelta p.2 N/(N:ℝ)
  let T : ℝ := (t:ℝ)*((slab N-2:ℕ):ℝ)
  let g := axisSignal (t/3) 1 (coeffs (slab N) t)
  have ht0 : (0:ℝ)<t := by exact_mod_cast ht
  have hT : 0<T := by
    dsimp [T]
    apply mul_pos ht0
    exact_mod_cast (show 0<slab N-2 by omega)
  have hC : Continuous (fun x => Real.exp (g x)) := Real.continuous_exp.comp (axisSignal_cont _ _ _)
  have hP : Function.Periodic (fun x => Real.exp (g x)) 1 := by
    intro x
    dsimp [g]
    rw [axisSignal_periodic]
  apply direction_probability_of_moment N r 0 L (excluded N p) T (u:ℝ) (ε:ℝ) hT
  · change (∫ x in domain N p, Real.exp (((t:ℝ)*((slab N-2:ℕ):ℝ))*directionValue N r 0 x))≤(u:ℝ)
    simp_rw [←axisValue N r hK t]
    change (∫ x in domain N p, Real.exp (g x))≤(u:ℝ)
    rw [←guardUnit_integral hL hL' hC hP]
    exact hm
  · have heq : -T*(r.hs (0:Fin 28)).real.c =
        -((t*((slab N-2:ℕ):ℚ)*(r.hs (0:Fin 28)).c:ℚ):ℝ) := by
      dsimp [T,RH.real]
      push_cast
      ring
    rw [heq]
    have h := cap_chernoff hx he hn
    simpa only [Rat.cast_mul,probabilityWeight] using h

#print axioms actual_from_moment

theorem actual_from_full_circle {N : ℕ} {p : Record × Item} (r : Layer)
    (hK : 4≤slab N) (hL : 0≤exactDelta p.2 N/(N:ℝ)) (hL' : exactDelta p.2 N/(N:ℝ)≤1)
    {t u ε : ℚ} (ht : 0<t)
    (he : 0≤ε*probabilityWeightQ 0)
    (hx : 0≤t*((slab N-2:ℕ):ℚ)*(r.hs (0:Fin 28)).c)
    (hn : u≤ε*probabilityWeightQ 0*expLo (t*((slab N-2:ℕ):ℚ)*(r.hs (0:Fin 28)).c))
    (hm : (∫ x in (0:ℝ)..1, Real.exp (axisSignal (t/3) 1 (coeffs (slab N) t) x))≤(u:ℝ)) :
    (volume (domain N p ∩ directionBad N r 0)).toReal ≤ (ε:ℝ)*probabilityWeight 0 := by
  apply actual_from_moment r hK hL hL' ht he hx hn
  let g := fun x => Real.exp (axisSignal (t/3) 1 (coeffs (slab N) t) x)
  have h0 : IntegrableOn g (Ico (0:ℝ) 1) :=
    ((Real.continuous_exp.comp (axisSignal_cont _ _ _)).integrableOn_Icc (μ:=volume)
      (a:=0) (b:=1)).mono_set Ico_subset_Icc_self
  have hsub : guardUnit N p ⊆ Ico 0 1 := inter_subset_right
  calc
    (∫ x in guardUnit N p, g x) ≤ ∫ x in Ico (0:ℝ) 1, g x :=
      setIntegral_mono_set h0 (ae_of_all _ (fun x => Real.exp_nonneg _)) (ae_of_all _ (fun x hx => hsub hx))
    _ = ∫ x in (0:ℝ)..1, g x := by rw [intervalIntegral.integral_of_le (by norm_num),setIntegral_congr_set Ico_ae_eq_Ioc]
    _ ≤ _ := hm

#print axioms actual_from_full_circle
end GBLinnikShortQ0Gateway
