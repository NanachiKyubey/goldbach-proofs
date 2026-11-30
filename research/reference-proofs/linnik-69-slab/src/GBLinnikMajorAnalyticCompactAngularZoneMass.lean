import GBLinnikMajorAnalyticCompactAngularZones
import GBLinnikMajorAnalyticCompactBetaTwoSided

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikMinor
open GBLinnikMajorAnalyticCompactSineEnergy (model_energy)

noncomputable section

def baseInterval : Set ℝ := Ioc (-(1/2:ℝ)) (1/2)
def zone1 (N : ℕ) : Set ℝ := {β : ℝ | |(N:ℝ)*β|≤1}
def zone2 (N : ℕ) : Set ℝ := {β : ℝ | 1 < |(N:ℝ)*β|} ∩ {β : ℝ | |(N:ℝ)*β|≤2}
def zone3 (N : ℕ) : Set ℝ := {β : ℝ | 2 < |(N:ℝ)*β|} ∩ {β : ℝ | |(N:ℝ)*β|≤3}
def zone4 (N : ℕ) : Set ℝ := {β : ℝ | 3 < |(N:ℝ)*β|}

lemma zone_measurable (N : ℕ) :
    MeasurableSet (zone1 N) ∧ MeasurableSet (zone2 N) ∧
    MeasurableSet (zone3 N) ∧ MeasurableSet (zone4 N) := by
  have h : Continuous (fun β : ℝ => |(N:ℝ)*β|) := (continuous_const.mul continuous_id).abs
  exact ⟨measurableSet_le h.measurable measurable_const,
    (measurableSet_lt measurable_const h.measurable).inter (measurableSet_le h.measurable measurable_const),
    (measurableSet_lt measurable_const h.measurable).inter (measurableSet_le h.measurable measurable_const),
    measurableSet_lt measurable_const h.measurable⟩

def zoneMass (N : ℕ) (s : Set ℝ) : ℝ :=
  (∫ β in s ∩ baseInterval,rho N β)/((3:ℝ)*N/8)

lemma rho_interval_energy {N : ℕ} (hN : 2<N) :
    (∫ β in baseInterval,rho N β)=((3:ℝ)*N/8) := by
  have hn : 0<N := by omega
  have hf : Function.Periodic (rho N) 1 := by
    intro β
    have hh := model_period_one N β
    unfold rho
    rw [discreteMain_model hn,discreteMain_model hn,hh]
  have ht := hf.intervalIntegral_add_eq (-(1/2:ℝ)) 0
  norm_num at ht
  unfold baseInterval
  rw [←intervalIntegral.integral_of_le (by norm_num),ht]
  exact model_energy hN

lemma zoneMass_le_one {N : ℕ} (hN : 2<N) (s : Set ℝ) (hs : MeasurableSet s) :
    zoneMass N s≤1 := by
  have hI : IntegrableOn (rho N) baseInterval :=
    (rho_continuous N).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0<((3:ℝ)*N/8) := by positivity
  unfold zoneMass
  apply (div_le_one hn).2
  rw [← rho_interval_energy hN]
  exact setIntegral_mono_set hI (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall inter_subset_right)

lemma angular_four_zones {N K d q a : ℕ} (hN : 2<N) (hK : 4≤K) (hd : d≤10)
    {c : ℝ} (hc : 0≤c) (hC : (2:ℝ)^K≤c*N) :
    let z := shiftSpectrum K ((a:ℝ)/q)
    angularMean N K d q a ≤
      zonePower d z (zoneSlope K c)*zoneMass N (zone1 N) +
      zonePower d z (zoneSlope K c*2)*zoneMass N (zone2 N) +
      zonePower d z (zoneSlope K c*3)*zoneMass N (zone3 N) +
      zoneMass N (zone4 N) := by
  intro z
  let A := zonePower d z (zoneSlope K c)
  let B := zonePower d z (zoneSlope K c*2)
  let C := zonePower d z (zoneSlope K c*3)
  let Z := fun β => A*(zone1 N).indicator (rho N) β+B*(zone2 N).indicator (rho N) β+
    C*(zone3 N).indicator (rho N) β+(zone4 N).indicator (rho N) β
  obtain ⟨hs1,hs2,hs3,hs4⟩ := zone_measurable N
  have hI : IntegrableOn (rho N) baseInterval :=
    (rho_continuous N).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 := (hI.indicator hs1).const_mul A
  have h2 := (hI.indicator hs2).const_mul B
  have h3 := (hI.indicator hs3).const_mul C
  have h4 := hI.indicator hs4
  have hz (β : ℝ) : angular K d q a β*rho N β≤Z β := by
    have hr : 0≤rho N β := sq_nonneg _
    have hn : 0<N := by omega
    by_cases hA : |(N:ℝ)*β|≤1
    · have ha := angular_zone (q:=q) (a:=a) (d:=d) hK hn hc hC hA
      have hb : ¬1 < |(N:ℝ)*β| := not_lt_of_ge hA
      have h2 : ¬2 < |(N:ℝ)*β| := by linarith
      have h3 : ¬3 < |(N:ℝ)*β| := by linarith
      have hh : angular K d q a β≤A := by unfold A z; simpa only [mul_one] using ha
      simpa [-abs_mul,Z,zone1,zone2,zone3,zone4,Set.indicator,hA,hb,h2,h3] using mul_le_mul_of_nonneg_right hh hr
    · have hA' := lt_of_not_ge hA
      by_cases hB : |(N:ℝ)*β|≤2
      · have hh : angular K d q a β≤B := angular_zone hK hn hc hC hB
        have h2 : ¬2 < |(N:ℝ)*β| := not_lt_of_ge hB
        have h3 : ¬3 < |(N:ℝ)*β| := by linarith
        simpa [-abs_mul,Z,zone1,zone2,zone3,zone4,Set.indicator,hA,hA',hB,h2,h3] using mul_le_mul_of_nonneg_right hh hr
      · have hB' := lt_of_not_ge hB
        by_cases hC' : |(N:ℝ)*β|≤3
        · have hh : angular K d q a β≤C := angular_zone hK hn hc hC hC'
          have h3 : ¬3 < |(N:ℝ)*β| := not_lt_of_ge hC'
          simpa [-abs_mul,Z,zone1,zone2,zone3,zone4,Set.indicator,hA,hA',hB,hB',hC',h3] using mul_le_mul_of_nonneg_right hh hr
        · have hC'' := lt_of_not_ge hC'
          have hh : angular K d q a β≤1 :=
            (angular_bounds (q:=q) (a:=a) hK hd β).2.trans
              (pow_le_one₀ (norm_nonneg _) (norm_shift K hK _))
          simpa [-abs_mul,Z,zone1,zone2,zone3,zone4,Set.indicator,hA,hA',hB,hB',hC',hC''] using mul_le_of_le_one_left hr hh
  have hA' : IntegrableOn (fun β => angular K d q a β*rho N β) baseInterval :=
    ((angular_continuous K d q a).mul (rho_continuous N)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB' : IntegrableOn Z baseInterval := ((h1.add h2).add h3).add h4
  have he := integral_mono hA' hB' hz
  have hEq : (∫ β in baseInterval,Z β) =
      A*(∫ β in zone1 N ∩ baseInterval,rho N β)+
      B*(∫ β in zone2 N ∩ baseInterval,rho N β)+
      C*(∫ β in zone3 N ∩ baseInterval,rho N β)+(∫ β in zone4 N ∩ baseInterval,rho N β) := by
    have hZ : Z = ((fun β => A*(zone1 N).indicator (rho N) β)+(fun β => B*(zone2 N).indicator (rho N) β))+
       (fun β => C*(zone3 N).indicator (rho N) β)+(zone4 N).indicator (rho N) := rfl
    have hx4 := integral_add ((h1.add h2).add h3) h4
    have hx3 := integral_add (h1.add h2) h3
    have hx2 := integral_add h1 h2
    simp only [Pi.add_apply] at hx4 hx3 hx2
    rw [hZ]
    simp only [Pi.add_apply]
    rw [hx4,hx3,hx2]
    simp only [integral_const_mul,integral_indicator hs1,integral_indicator hs2,integral_indicator hs3,
      integral_indicator hs4,Measure.restrict_restrict hs1,Measure.restrict_restrict hs2,
      Measure.restrict_restrict hs3,Measure.restrict_restrict hs4]
  rw [hEq] at he
  unfold angularMean zoneMass
  rw [intervalIntegral.integral_of_le (by norm_num)]
  change (∫ β in baseInterval,angular K d q a β*rho N β)/((3:ℝ)*N/8)≤_
  have hn : 0<((3:ℝ)*N/8) := by positivity
  rw [div_le_iff₀ hn]
  convert he using 1
  unfold A B C
  field_simp [hn.ne']

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.angular_four_zones
