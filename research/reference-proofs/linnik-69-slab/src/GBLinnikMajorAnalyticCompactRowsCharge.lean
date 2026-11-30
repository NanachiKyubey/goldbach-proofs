import GBLinnikMajorAnalyticCompactEndpointTransfer
import GBLinnikMajorAnalyticCompactCertifiedEndpoints
import GBLinnikMajorAnalyticCompactGeneralQ1

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowScale
open GBLinnikMajorAnalyticCompactGeneralCharge GBLinnikMajorAnalyticCompactGeneralQ1
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticCompletedZeros

lemma item_good (i : Item) (hi : i ∈ certifiedItems) : good i.2.1 := by
  have h : (i.1,i.2.1) ∈ certifiedItems.map (fun i => (i.1,i.2.1)) := List.mem_map.mpr ⟨i,hi,rfl⟩
  rw [fitted_items] at h
  exact (all_checked _ h).1

lemma usable_scales {i : Item} (hi : i ∈ certifiedItems)
    {N : ℕ} (hN : i.2.1.lo≤N) {L : ℝ}
    (hLu : L≤(i.2.1.delta:ℝ)/(N:ℝ)) :
    let r := i.2.1
    let U := (r.capU:ℝ)
    let Y := (r.Y:ℝ)
    10^20≤N ∧ 0<r.Q ∧ r.Q≤2^100 ∧ 60≤U ∧
    (r.Q:ℝ)*U≤Y ∧ Y≤(N:ℝ) ∧ U≤(N:ℝ)^(1/4:ℝ) ∧
      2*Real.pi*L/paramN N+16*shiftRate≤U := by
  intro r U Y
  obtain ⟨hn,hq,hq2,_,hu,hqu,hy,hu2,hshift⟩ := good_scales r (item_good i hi) hN
  have hp : 0<paramN N := by
    have hn0 : 0<N := by omega
    unfold paramN
    positivity
  have hn0 : 0≤(N:ℝ) := by positivity
  refine ⟨hn,hq,hq2,hu,hqu,hy.trans ?_,hu2,?_⟩
  · exact div_le_self hn0 (by norm_num)
  · apply le_trans _ hshift
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLu (by positivity : 0≤2*Real.pi)) hp.le
    change 2*Real.pi*L/paramN N+16*shiftRate ≤ 2*Real.pi*((i.2.1.delta:ℝ)/(N:ℝ))/paramN N+16*shiftRate
    linarith only [h]

theorem major_rows_all (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    {L δ : ℝ} (hL : 0≤L) (hL2 : 2*L≤1) (hLu : L≤(i.2.1.delta:ℝ)/(N:ℝ))
    (hδ : (i.2.2.1.deltaLo:ℝ)≤δ)
    (B : Set ℝ) (hB : MeasurableSet B)
    (s : ∀ j : Fin ((i.2.1.Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1))
    (M w : ℝ→ℂ) (hm : Measurable M)
    (hw : ∀ᵐ x ∂volume.restrict B, ‖w x‖≤1)
    (hI : IntegrableOn (fun β => ‖oddLambda N β-M β‖^2) B)
    (hFS : MemLp (fun β => ‖oddPrime N β-M β‖) 2 (volume.restrict B))
    (hFM : MemLp (fun β => ‖M β‖) 2 (volume.restrict B))
    (hSub : B⊆Ioc (-L) (-L+1))
    (hPullE : (∫ β in B, ‖oddLambda N β-M β‖^2) =
      2*(∑ j, (arcNorm (s j) L (oddLambdaCentered N))^2))
    (hPullM : (∫ β in B, ‖M β‖^2) =
      2*(∑ j, ∫ β in -L..L, ∑ _a ∈ s j,
        ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2)) :
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)+modelCap i.2.1.Q*betaUnit δ
      ≤ (i.2.2.2.1:ℝ) := by
  obtain ⟨hn,hq,hq2,hu,hqu,hy,hu2,hsft⟩ := usable_scales hi hN hLu
  letI : NeZero i.2.1.Q := ⟨hq.ne'⟩
  obtain ⟨hc,ha,_⟩ := numeric_caps i hi
  exact (general_major_charge hn hq2 hGRH hL hL2 hu hqu hu2 hsft B hB s hs M w hm hw hI hFS hFM hSub hPullE hPullM).trans
    ((endpoint_all_cost (item_good i hi) hc hN hHi hL hLu le_rfl hy hδ).trans (by exact_mod_cast ha))

theorem major_rows_one (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    {L δ : ℝ} (hL : 0≤L) (hL2 : 2*L≤1) (hLu : L≤(i.2.1.delta:ℝ)/(N:ℝ))
    (hδ : (i.2.2.1.deltaLo:ℝ)≤δ)
    (B : Set ℝ) (hB : MeasurableSet B) [IsFiniteMeasure (volume.restrict B)]
    (s : Finset (ZMod 1)) (M w : ℝ→ℂ)
    (hw : ∀ᵐ x ∂volume.restrict B, ‖w x‖≤1)
    (hI : IntegrableOn (fun β => ‖oddLambda N β-M β‖^2) B)
    (hFS : MemLp (fun β => ‖oddPrime N β-M β‖) 2 (volume.restrict B))
    (hFM : MemLp (fun β => ‖M β‖) 2 (volume.restrict B))
    (hVol : volume.real B≤4*L)
    (hPullE : (∫ β in B, ‖oddLambda N β-M β‖^2) =
      2*(arcNorm s L (oddLambdaCentered N))^2)
    (hPullM : (∫ β in B, ‖M β‖^2) =
      2*(∫ β in -L..L, ∑ _a ∈ s, ‖moebiusRatio 1*discreteMain N β‖^2)) :
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)+betaUnit δ
      ≤ (i.2.2.2.2:ℝ) := by
  obtain ⟨hn,hq,_,hu,hqu,hy,hu2,hsft⟩ := usable_scales hi hN hLu
  obtain ⟨hc,_,ha⟩ := numeric_caps i hi
  have hq1 : (1:ℝ) ≤ i.2.1.Q := by exact_mod_cast hq
  have hu' : (0:ℝ) ≤ i.2.1.capU := by linarith
  have hQU := (mul_le_mul_of_nonneg_right hq1 hu').trans hqu
  exact (general_q1_charge hn hGRH hL hL2 hu hQU hu2 hsft B hB s M w hw hI hFS hFM hVol hPullE hPullM).trans
    ((endpoint_one_cost (item_good i hi) hc hN hHi hL hLu le_rfl hy hδ).trans (by exact_mod_cast ha))

end GBLinnikMajorAnalyticCompactRowsCharge
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.major_rows_all
#print axioms GBLinnikMajorAnalyticCompactRowsCharge.major_rows_one
