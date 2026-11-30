import GBLinnikPolygonOddPeriod
import GBLinnikPolygonFiniteCharge

open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open Enclosure Rational GBLinnikPolygon.Shell GBLinnikMinor GBLinnikWeights
open GBLinnikSlabs GBLinnikFourier GBLinnikCircle GBLinnikPolygon.OddPeriod
open GBLinnikMajorAnalyticCompactPrimePower

/-- An independently verified adaptive compact cell supplies the exact minor
pointwise shell and Abel terms. The only analytic hypotheses here are the
continuous-spectrum supremum and exceptional complement measures. -/
theorem checked_odd_bound (r : Array Layer) (nD d : ℕ)
    (hL : 4 ≤ slab nD) (hd : d ≤ 10) (hr : 0 < r.size)
    (hcheck : ∀ j < r.size, (r[j]!).Checked d)
    (L : ℝ) (M : Set ℝ) (hM : MeasurableSet M)
    (S₂ : ℚ) (ε : Array ℚ) (hS : 0 ≤ S₂)
    (hsup : ∀ t ∈ Ioc (-L) (1-L) \ M, ‖oddPrime nD t‖^2 ≤ (S₂:ℝ))
    (hMass : ∀ j < r.size, (volume ((Ioc (-L) (1-L) \ M) ∩
      bad nD r.size j (fun i => r[i]!.hs))).toReal ≤ (ε[j]!:ℝ)) :
    -((r[0]!.top : ℝ) * ∫ t in Ioc (-L) (1-L) \ M, OddPeriod.A (oddPrime nD) nD t) -
      (charge r S₂ ε : ℝ) ≤ ∫ t in Ioc (-L) (1-L) \ M, (GBLinnikOddCirclePeriod.f nD d t).re := by
  let I := Ioc (-L) (1-L) \ M
  let ν := volume.restrict I
  let S := oddPrime nD
  let H := (r[0]!.top : ℝ)
  let E := fun j => (envelope r j:ℝ)
  let J := fun j => bad nD r.size j (fun i => r[i]!.hs)
  have hsub : I ⊆ Ioc (-L) (1-L) := sdiff_subset
  have hr' : (measure L).restrict I = ν := Measure.restrict_restrict_of_subset hsub
  have hg := shiftSpectrum_cont (slab nD)
  have hSc : Continuous S := odd_continuous nD
  have contF : Continuous (F S nD d) := by unfold F shiftedPolynomial wave; fun_prop
  have contA : Continuous (OddPeriod.A S nD) := by unfold OddPeriod.A; fun_prop
  have contX : Continuous (X S nD d H) := by unfold X excess shiftedPolynomial; fun_prop
  have hInt {α : Type} [NormedAddCommGroup α] (f : ℝ → α) (hf : Continuous f) :
      IntegrableOn f I (measure L) :=
    (show Integrable f (measure L) from (hf.intervalIntegrable (-L) (1-L)).1).integrableOn
  have hE : Monotone E := fun _ _ h => (Rat.cast_le (K:=ℝ)).mpr (envelope_mono r h)
  have hE0 : E 0 = 0 := by simp [E,envelope]
  have hJ : ∀ j < r.size, MeasurableSet (J j) :=
    fun j _ => bad_measurable _ _ _ _
  have hTop : ∀ t ∈ I, t ∉ J r.size := by intro t _; simp [J,bad]
  have hMass' : ∀ j < r.size, (((measure L).restrict I) (J j)).toReal ≤ (ε[j]!:ℝ) := by
    intro j hj
    rw [hr',Measure.restrict_apply (hJ j hj),Set.inter_comm]
    exact hMass j hj
  have hShell : ∀ t ∈ I, ∀ j ≤ r.size, t ∉ J j → excess nD d H t ≤ E j := by
    intro t _ j hj ht
    let z := shiftSpectrum (slab nD) t
    have hz₁ : ‖z‖ ≤ 1 := norm_shift _ hL _
    have hz₂' : ‖(z-(1/5:ℂ))/(4/5:ℂ)‖ ≤ 1 := shift_disk _ hL _
    have hn4 : ‖(4/5:ℂ)‖ = (4/5:ℝ) := by norm_num [norm_div]
    have hz₂ : ‖z-(1/5:ℂ)‖ ≤ (4/5:ℝ) := by
      simpa [norm_div, hn4, div_le_iff₀ (show (0:ℝ)<4/5 by norm_num)] using hz₂'
    have hpoint (U B T : ℝ) (hh : ‖shiftedPolynomial d z‖ ≤ ‖z‖^2*U)
      (hb : ‖z‖^2 ≤ B) (hh' : B*max 0 (U-H) ≤ T) :
      excess nD d H t ≤ T := by
      have hb0 : 0 ≤ B := (sq_nonneg _).trans hb
      have hu : 0 ≤ max 0 (U-H) := le_max_left _ _
      apply le_trans ?_ hh'
      unfold excess
      apply max_le (mul_nonneg hb0 hu)
      change ‖shiftedPolynomial d z‖ - H*‖z‖^2 ≤ _
      calc
        _ ≤ ‖z‖^2*(U-H) := by linarith
        _ ≤ ‖z‖^2*max 0 (U-H) := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hb hu
    by_cases hj' : j < r.size
    · have hv : inside (fun i => ((r[j]!).hs i).real) ⟨z.re,z.im⟩ := by
        simpa [J,bad,hj',z] using ht
      have hb := Layer.sound _ d (hcheck j hj') z hv hz₁ hz₂
      refine hpoint (r[j]!.top : ℝ) (r[j]!.rad : ℝ) (E j) ?_ hb.2 ?_
      · unfold shiftedPolynomial
        rw [show 12-d = 2+(10-d) by omega,pow_add,mul_assoc,norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_left hb.1 (by positivity)
      · by_cases hj₀ : j = 0
        · subst j
          simp [H,E,envelope]
        · have hh := (Rat.cast_le (K:=ℝ)).mpr (envelope_ge r j (by omega) hj')
          simpa [H,E] using hh
    · have hj₀ : j = r.size := by omega
      subst j
      have hzsq : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
      apply hpoint 1 1 (E r.size) (by simpa using poly_bound hd hz₁ hz₂') hzsq
      have hh := (Rat.cast_le (K:=ℝ)).mpr (envelope_top r hr)
      simpa [H,E] using hh
  have h := minor_generic S nD d r.size H (μ:=measure L) inferInstance
    (measurableSet_Ioc.diff hM) (hInt _ contF) (hInt _ contA) (hInt _ contX)
    J E (fun j => (ε[j]!:ℝ)) hE0 hE hJ hTop hShell S₂ (Rat.cast_nonneg.mpr hS) hsup hMass'
  have hF : F S nD d = GBLinnikOddCirclePeriod.f nD d := F_odd nD d
  have hint : Integrable (F S nD d) ν := by rw [← hr']; exact hInt _ contF
  have hre : (∫ t, F S nD d t ∂ν).re = ∫ t, (F S nD d t).re ∂ν :=
    (Complex.reCLM.integral_comp_comm hint).symm
  change -(H * ∫ t, OddPeriod.A S nD t ∂(measure L).restrict I) -
    (S₂:ℝ) * ∑ j ∈ Finset.range r.size, (E (j+1)-E j)*(ε[j]!:ℝ) ≤
    (∫ t, F S nD d t ∂(measure L).restrict I).re at h
  rw [hr',hre,hF] at h
  rw [charge_cast]
  exact h
end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.checked_odd_bound
