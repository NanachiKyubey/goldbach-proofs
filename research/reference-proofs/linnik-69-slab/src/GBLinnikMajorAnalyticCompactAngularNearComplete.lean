import GBLinnikMajorAnalyticCompactAngularNearIntegral
import GBLinnikMajorAnalyticCompactAngularNearMass

open MeasureTheory Set
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactBetaTwoSided (disc_square_even)
noncomputable section
set_option maxHeartbeats 600000

lemma zone2_equals {N : ℕ} (hN : 10^20≤N) :
    zoneMass N (zone2 N) =
      (2*(∫ β in 1/(N:ℝ)..2/(N:ℝ),rho N β))/((3:ℝ)*N/8) := by
  let t : ℝ := 1/(N:ℝ)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have h1 : (100:ℝ)≤N := by exact_mod_cast (show 100≤N by omega)
  have ht : 0<t := by unfold t; positivity
  have ht2 : 2*t<1/2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) h1
    change t≤_ at h
    linarith
  have he : zone2 N ∩ baseInterval=Ico (-(2*t)) (-t) ∪ Ioc t (2*t) := by
    ext β
    unfold zone2 baseInterval
    simp only [mem_inter_iff,mem_setOf_eq,mem_union,mem_Ico,mem_Ioc]
    rw [abs_mul,abs_of_pos hn,mul_comm (N:ℝ) |β|,←div_lt_iff₀ hn,←le_div_iff₀ hn]
    change (t < |β| ∧ |β|≤2/(N:ℝ)) ∧ _ ↔ _
    rw [show (2:ℝ)/N=2*t by unfold t; ring,lt_abs,abs_le]
    constructor
    · rintro ⟨⟨hpos|hneg,⟨ha,hb⟩⟩,_⟩
      · exact Or.inr ⟨hpos,hb⟩
      · exact Or.inl ⟨ha,by linarith⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨⟨Or.inr (by linarith),⟨h1,by linarith⟩⟩,⟨by linarith,by linarith⟩⟩
      · exact ⟨⟨Or.inl h1,⟨by linarith,h2⟩⟩,⟨by linarith,by linarith⟩⟩
  have hd : Disjoint (Ico (-(2*t)) (-t)) (Ioc t (2*t)) := by
    apply Set.disjoint_left.mpr
    intro β hβ hβ'
    have ha := hβ.2
    have hb := hβ'.1
    linarith
  have hI := (rho_continuous N).integrableOn_Icc (μ:=volume) (a:=-(2*t)) (b:=-t)
  have hJ := (rho_continuous N).integrableOn_Icc (μ:=volume) (a:=t) (b:=2*t)
  unfold zoneMass
  rw [he,setIntegral_union hd measurableSet_Ioc (hI.mono_set Ico_subset_Icc_self) (hJ.mono_set Ioc_subset_Icc_self),
    integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -(2*t)≤ -t by linarith),
    ←intervalIntegral.integral_of_le (show t≤2*t by linarith)]
  have h := intervalIntegral.integral_comp_neg (rho N) (a:=t) (b:=2*t)
  have hr (β : ℝ) : rho N (-β)=rho N β := disc_square_even N β
  simp_rw [hr] at h
  rw [←h,←two_mul]
  congr 3
  unfold t
  ring

theorem zone2_exact_bound {N : ℕ} (hN : 10^20≤N) :
    zoneMass N (zone2 N) ≤ 1.001*(4/3)*(2/3-2*Real.log (4/3)) := by
  let t : ℝ := 1/(N:ℝ)
  let C : ℝ := 1.001*(N:ℝ)^2/4
  let g : ℝ→ℝ := fun β => C*kern2 ((N:ℝ)*β)
  let S : Set ℝ := Ioc t (2*t)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ht : 0<t := by unfold t; positivity
  have htN : (N:ℝ)*t=1 := by unfold t; field_simp
  have h2t : (N:ℝ)*(2*t)=2 := by linarith only [htN]
  have hI : IntegrableOn (rho N) S :=
    (rho_continuous N).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG : IntegrableOn g S := by
    refine (show IntegrableOn g (Icc t (2*t)) from ?_).mono_set Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    unfold g kern2
    apply continuousOn_const.mul
    have hL : ContinuousOn (fun β : ℝ => (N:ℝ)*β) (Icc t (2*t)) := continuousOn_const.mul continuousOn_id
    apply continuousOn_const.div ((hL.pow 2).mul ((hL.add continuousOn_const).pow 2))
    intro β hb
    have hβ : 0<β := ht.trans_le hb.1
    change ((N:ℝ)*β)^2*((N:ℝ)*β+1)^2≠0
    positivity
  have hPt (β : ℝ) (hb : β∈S) : rho N β≤g β := by
    have h := near_mass_point hN (show t<β from hb.1)
      (show β≤(2:ℝ)/N by simpa only [t,mul_one_div] using hb.2)
    refine h.trans_eq ?_
    unfold g C kern2
    have hβ0 := ht.trans hb.1
    have hβ1 : 0<β+t := by positivity
    have hE : (N:ℝ)*β+1=(N:ℝ)*(β+t) := by linarith only [htN]
    rw [hE]
    change _ = _
    change 1.001/(4*(N:ℝ)^2*β^2*(β+t)^2) = _
    field_simp
    <;> ring
  have hm : (∫ β in S, rho N β)≤∫ β in S, g β :=
    integral_mono_ae hI hG (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hb
      exact hPt β hb)
  have ht' : t≤2*t := by linarith
  change (∫ β in Ioc t (2*t),rho N β)≤_ at hm
  rw [←intervalIntegral.integral_of_le ht'] at hm
  have hGe : (∫ β in S,g β)=C*((N:ℝ)⁻¹*(2/3-2*Real.log (4/3))) := by
    unfold S g
    rw [←intervalIntegral.integral_of_le ht',intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left kern2 hn.ne',htN,h2t,smul_eq_mul,integral_kern2]
  rw [hGe] at hm
  rw [zone2_equals hN]
  have he : (2:ℝ)/N=2*t := by unfold t; ring
  rw [he]
  change 2*(∫ β in t..2*t,rho N β)/((3:ℝ)*N/8)≤_
  have hP : 0<((3:ℝ)*N/8) := by positivity
  apply (div_le_iff₀ hP).2
  unfold C at hm
  have hn' : (N:ℝ)^2*(N:ℝ)⁻¹=(N:ℝ) := by field_simp
  have hz : (1.001*(N:ℝ)^2/4)*((N:ℝ)⁻¹*(2/3-2*Real.log (4/3))) =
      1.001*(N:ℝ)/4*(2/3-2*Real.log (4/3)) := by
    calc
      _ = 1.001/4*((N:ℝ)^2*(N:ℝ)⁻¹)*(2/3-2*Real.log (4/3)) := by ring
      _ = _ := by rw [hn']; ring
  rw [hz] at hm
  linarith only [hm]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.zone2_exact_bound
