import GBLinnikPureDir11OctCaps
import GBLinnikGateFreeMomentGeneral
import GBLinnikPureDir7Link
import GBLinnikDirectionMomentLink
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Finset Set MeasureTheory GBLinnikTransfer
namespace GBLinnikPureDir7.Wide11Oct
open GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikWeights GBLinnikDirectionMomentLink

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def coeffs9 (n : ℕ) : List ℚ := [t/3,2*t/3] ++ List.replicate n t ++ [2*t/3,t/3]

noncomputable abbrev osc9 := GBLinnikGateFree.osc p q
noncomputable abbrev oscillators9 := GBLinnikGateFree.oscillators p q t
noncomputable abbrev moment9 := GBLinnikGateFree.moment p q t

lemma oscillators_of_coeffs (n : ℕ) : oscillators9 n = (coeffs9 n).map osc9 := by
  simp [oscillators9,GBLinnikGateFree.oscillators,coeffs9,osc9,List.map_replicate]

lemma dir7_coeffs {L n : ℕ}
    (h : coeffs9 n = List.ofFn (fun i : Fin L => t*wfQ L (i.val+1))) (N : ℕ)
    (hL : slab N=L) (h4 : 4≤L) (r : Layer) (x : ℝ) :
    Real.exp (((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r (⟨11,by decide⟩ : Fin 28) x) =
      orbitProduct (oscillators9 n) (2*x) := by
  have ht := actual_moment N r (⟨11,by decide⟩ : Fin 28) x (t:ℝ) (hL ▸ h4)
  rw [hL] at ht
  rw [ht,oscillators_of_coeffs,h,List.map_ofFn,orbitProduct_ofFn]
  have ha : (r.hs (⟨11,by decide⟩ : Fin 28)).real.a = (p:ℝ) := by
    norm_num [Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,p]
  have hb : (r.hs (⟨11,by decide⟩ : Fin 28)).real.b = (q:ℝ) := by
    norm_num [Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,q]
  apply prod_congr rfl
  intro i _
  rw [ha,hb]
  simp only [Function.comp_apply, osc9, GBLinnikGateFree.osc, GBLinnikTransfer.dirProj]
  push_cast
  rw [cast_wfQ,←cos_phase_fract,←sin_phase_fract]
  rw [pow_succ]
  rw [show (2:ℝ)^i.val * 2 * x = (2:ℝ)^i.val * (2*x) by ring]

lemma orbit_osc_cont (n : ℕ) : Continuous (orbitProduct (oscillators9 n)) := by
  apply orbitProduct_cont
  rw [oscillators_of_coeffs,List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf

  unfold osc9 GBLinnikGateFree.osc
  fun_prop

lemma orbit_osc_period (n : ℕ) : Function.Periodic (orbitProduct (oscillators9 n)) 1 := by
  apply orbitProduct_period
  rw [oscillators_of_coeffs,List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  intro x
  unfold osc9 GBLinnikGateFree.osc
  rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]

lemma orbit_osc_nonneg (n : ℕ) : ∀ x, 0 ≤ orbitProduct (oscillators9 n) x := by
  apply orbitProduct_nonneg
  rw [oscillators_of_coeffs,List.forall_iff_forall_mem]
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  intro x
  exact (Real.exp_pos _).le

lemma integral_double_period (n : ℕ) (a : ℝ) :
    (∫ x in a..a+1, orbitProduct (oscillators9 n) (2*x)) = moment9 n := by
  let f := orbitProduct (oscillators9 n)
  have hper : Function.Periodic f 1 := orbit_osc_period n
  have hc : Continuous f := orbit_osc_cont n
  have hper2 : Function.Periodic f 2 := by simpa using hper.nat_mul 2
  have h01 := hper.intervalIntegral_add_eq (1:ℝ) (0:ℝ)
  change (∫ x in a..a+1, f (2*x)) = ∫ x in (0:ℝ)..1, f x
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0)]
  simp only [smul_eq_mul]
  rw [show (2:ℝ)*(a+1)=2*a+2 by ring,hper2.intervalIntegral_add_eq (2*a) 0]
  norm_num
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (0:ℝ) 1) (hc.intervalIntegrable (μ:=volume) (1:ℝ) 2)
  have hh : (∫ x in (1:ℝ)..2, f x) = ∫ x in (0:ℝ)..1, f x := by simpa only [show (1:ℝ)+1=2 by norm_num,zero_add] using h01
  rw [hh] at hs
  linarith

/-- Actual pure direction bound on the translated period, and thus on the
    minor subset. Only the numeric moment input is needed. -/
theorem actual_direction11_minor_moment {L n : ℕ}
    (h : coeffs9 n = List.ofFn (fun i : Fin L => t*wfQ L (i.val+1))) (N : ℕ)
    (hL : slab N=L) (h4 : 4≤L) (r : Layer) (A : ℝ) (M : Set ℝ)
    (_hM : MeasurableSet M) {U : ℝ} (hU : moment9 n ≤ U) :
    ∫ x in Ioc (-A) (1-A) \ M,
      Real.exp (((t:ℝ)*((L-2:ℕ):ℝ))*directionValue N r (⟨11,by decide⟩ : Fin 28) x) ≤ U := by
  simp_rw [dir7_coeffs h N hL h4 r]
  let f := fun x => orbitProduct (oscillators9 n) (2*x)
  have hf : Continuous f := (orbit_osc_cont n).comp (by fun_prop)
  have hI : IntegrableOn f (Ioc (-A) (1-A)) := (hf.intervalIntegrable _ _).1
  have hmono : (∫ x in Ioc (-A) (1-A) \ M, f x) ≤ ∫ x in Ioc (-A) (1-A), f x := by
    exact setIntegral_mono_set hI (Filter.Eventually.of_forall fun x => orbit_osc_nonneg n (2*x))
      (ae_of_all _ fun _ hx => hx.1)
  have hperiod : (∫ x in Ioc (-A) (1-A), f x) = moment9 n := by
    rw [← intervalIntegral.integral_of_le (by linarith : -A≤1-A)]
    simpa only [f, add_comm (-(A:ℝ)), sub_eq_add_neg] using integral_double_period n (-A)
  exact hmono.trans (hperiod.le.trans hU)

end GBLinnikPureDir7.Wide11Oct

#print axioms GBLinnikPureDir7.Wide11Oct.actual_direction11_minor_moment
