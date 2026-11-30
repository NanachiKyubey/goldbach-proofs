import GBLinnikMajorAnalyticCompactAngularZoneMass

open MeasureTheory Set
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactBetaTwoSided
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
noncomputable section

def rhoTail (N : ℕ) (D : ℝ) : ℝ :=
  zoneMass N {β | D < |(N:ℝ)*β|}

lemma rhoTail_equals {N : ℕ} (hN : 0<N) {D : ℝ} (hD : 0≤D)
    (hL : D/(N:ℝ)≤1/2) :
    rhoTail N D =
      ((∫ β in -(1/2:ℝ)..-(D/(N:ℝ)),rho N β)+
       (∫ β in D/(N:ℝ)..1/2,rho N β))/((3:ℝ)*N/8) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have h0 : 0≤D/(N:ℝ) := by positivity
  let I := Ioo (-(1/2:ℝ)) (-(D/(N:ℝ)))
  let J := Ioc (D/(N:ℝ)) (1/2)
  have hset : {β | D < |(N:ℝ)*β|} ∩ baseInterval = I∪J := by
    ext β
    simp only [mem_inter_iff,mem_setOf_eq,baseInterval,mem_union,I,J,mem_Ioo,mem_Ioc]
    rw [abs_mul,abs_of_pos hn,mul_comm (N:ℝ) |β|,← div_lt_iff₀ hn]
    rw [lt_abs]
    constructor
    · rintro ⟨h,⟨ha,hb⟩⟩
      rcases h with h|h
      · exact Or.inr ⟨h,hb⟩
      · exact Or.inl ⟨ha,by linarith⟩
    · intro h
      rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨Or.inr (by linarith),⟨ha,by linarith⟩⟩
      · exact ⟨Or.inl ha,⟨by linarith,hb⟩⟩
  have hd : Disjoint I J := by
    apply Set.disjoint_left.mpr
    intro β hβ hβ'
    have h1 := hβ.2
    have h2 := hβ'.1
    linarith
  have hI : IntegrableOn (rho N) I :=
    (rho_continuous N).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hJ : IntegrableOn (rho N) J :=
    (rho_continuous N).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold rhoTail zoneMass
  rw [hset,setIntegral_union hd measurableSet_Ioc hI hJ]
  unfold I J
  rw [← integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith),
      ←intervalIntegral.integral_of_le hL]

theorem rhoTail_bound {N : ℕ} (hN : 10^20≤N) {D : ℝ} (hD : 1<D)
    (hδ : D/(N:ℝ)≤1/10) : rhoTail N D≤betaUnit D := by
  rw [rhoTail_equals (by omega : 0<N) (by linarith) (hδ.trans (by norm_num))]
  exact normalized_two_sided_tail hN hD hδ

theorem zone4_bound {N : ℕ} (hN : 10^20≤N) :
    zoneMass N (zone4 N) ≤ 1.15/(720*Real.pi^2)+10^(-30:ℤ) := by
  have hN' : (100:ℝ)≤N := by exact_mod_cast (show 100≤N by omega)
  have hn : (0:ℝ)<N := by linarith
  have hd : (3:ℝ)/N≤1/10 := (div_le_iff₀ hn).2 (by linarith)
  change rhoTail N 3≤_
  refine (rhoTail_bound hN (by norm_num) hd).trans_eq ?_
  unfold betaUnit
  have hp := Real.pi_ne_zero
  field_simp [hp]
  <;> norm_num <;> ring

theorem zone3_bound {N : ℕ} (hN : 10^20≤N) :
    zoneMass N (zone3 N) ≤ 1.15*2/(135*Real.pi^2)+10^(-30:ℤ) := by
  have hN' : (100:ℝ)≤N := by exact_mod_cast (show 100≤N by omega)
  have hn : (0:ℝ)<N := by linarith
  have hd : (2:ℝ)/N≤1/10 := (div_le_iff₀ hn).2 (by linarith)
  have hI : IntegrableOn (rho N) baseInterval :=
    (rho_continuous N).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hM : zoneMass N (zone3 N)≤rhoTail N 2 := by
    unfold rhoTail zoneMass
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply setIntegral_mono_set (hI.mono_set inter_subset_right)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    exact Filter.Eventually.of_forall fun _ hx => ⟨hx.1.1,hx.2⟩
  refine hM.trans ((rhoTail_bound hN (by norm_num) hd).trans_eq ?_)
  unfold betaUnit
  have hp := Real.pi_ne_zero
  field_simp [hp]
  <;> norm_num <;> ring

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.zone4_bound
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.zone3_bound
