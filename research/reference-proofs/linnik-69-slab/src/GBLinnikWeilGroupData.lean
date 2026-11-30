import GBLinnikWeilPhysicalGroup

open Set MeasureTheory Real
namespace GBLinnikWeilGroupData
open GBLinnikWeilPhysicalGroup GBLinnikWeilCentralGrid GBLinnikWeilLogWeight
open GBLinnikWeilAtanCertificate
open GBLinnikWeilPointData
open GBLinnikSmallScalar (cD)
open GBLinnikSmallPhysicalParameters
open GBLinnikSmallRowBound (Scale)
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

structure Group where
  a : ℚ
  v : ℚ
  U : ℚ
  b : ℚ
  α : ℚ
  B : ℚ
  I : ℚ
  s : ℚ

namespace Group

def eArg (j : Group) : ℚ := j.b-5.69300021
def checks (j : Group) : Prop :=
  0 < j.a ∧ 1 ≤ j.U ∧ 2*piHi/(j.a*(2.3:ℚ)^2) ≤ j.U ∧
  eArg j ≤ 32 ∧ j.v*2.3/(2*piLo) ≤ PointUpper.lower (eArg j) ∧
  1/2+max 0 (j.b+1.01/2)/51.11 ≤ j.B ∧ 0 ≤ j.α ∧
  0 ≤ 0.14*j.B+j.α*j.I ∧ 0 ≤ j.s ∧ j.v*2.3*piHi/2 ≤ j.s^2 ∧
  j.s*(0.14*j.B+j.α*j.I) ≤ 0.758
instance (j : Group) : Decidable (checks j) := by unfold checks; infer_instance

theorem sound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18 < N)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (j : Group) (hJ : checks j) {u : ℝ} (hu : u ∈ Icc (j.a:ℝ) (j.v:ℝ))
    (hY : 1 < Yof N) (hQ : (q:ℝ) ≤ u*cD*√(Yof N))
    (hI : (∫ t in Ioi (0:ℝ), G (j.U:ℝ) t*weight (j.b:ℝ) 2.73739 51.11 t)/π ≤ (j.I:ℝ))
    (hMajor : ∀ t, G (j.U:ℝ) t ≤ (0.14:ℝ)*W t+(j.α:ℝ)*conv (j.U:ℝ) t) :
    let U₀ := 2*π/(u*cD^2)
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U₀ z.val.im) ∧
    Scale u (Yof N)*(∑' z : zeros χ,
      (analyticOrderNatAt χ.LFunction z.val : ℝ)*G U₀ z.val.im) ≤ 0.758 := by
  obtain ⟨ha,hU,hUc,he,hb,hB,hα,hBI,hs,hc,hK⟩ := hJ
  have he' := exp_lower_wide he hb
  have hB' := (Rat.cast_le (K:=ℝ)).mpr hB
  push_cast [Rat.cast_max] at hB'
  have hBI' := (Rat.cast_le (K:=ℝ)).mpr hBI
  have hK' := (Rat.cast_le (K:=ℝ)).mpr hK
  push_cast at hBI' hK'
  refine physical_group hN χ hχ hp hGRH (a:=(j.a:ℝ)) (v:=(j.v:ℝ))
    (α:=(j.α:ℝ)) (B:=(j.B:ℝ)) (I:=(j.I:ℝ)) (s:=(j.s:ℝ))
    (by exact_mod_cast ha) hu.1 hu.2 hY hQ (by exact_mod_cast hU) ?_ ?_
    (by norm_num at hB' ⊢; exact hB') (by exact_mod_cast hα) hI
    (by norm_num at hBI' ⊢; exact hBI') (by exact_mod_cast hs) ?_
    (by norm_num at hK' ⊢; exact hK') hMajor
  · unfold cD
    have h := (Rat.cast_le (K:=ℝ)).mpr hUc
    push_cast at h
    norm_num at h ⊢
    exact h
  · unfold cD
    have h := he'
    simp only [eArg, Rat.cast_sub] at h
    push_cast at h
    norm_num at h ⊢
    exact h
  · unfold cD
    have h := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at h
    norm_num at h ⊢
    exact h
end Group

#print axioms Group.sound
end GBLinnikWeilGroupData
