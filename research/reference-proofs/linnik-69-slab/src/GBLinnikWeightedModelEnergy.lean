import GBLinnikOuterActual
import GBLinnikMinorDyadicMerge

open MeasureTheory Set Finset Real
noncomputable section
namespace GBLinnikWeightedModelEnergy
open GBLinnikOuterActual GBLinnikOuterCoreTail GBLinnikSlabs LinnikMajorIndex
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikMajorAnalyticCompactTwins
open GBLinnikMajorAnalyticCompactWeightedTail
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikCircle GBLinnikMajorAnalyticCompactPrimePower

def atomEnergy (N : ℕ) (i : (ℕ × ℕ) × Bool) (β : ℝ) : ℝ :=
  G N ((center i:ℝ)+β)*‖atom N i β‖^2

def completedEnergy (N Q : ℕ) : ℝ :=
  ∑ i ∈ indices Q, ∫ β in -(1/2:ℝ)..1/2, atomEnergy N i β

theorem atomEnergy_cont (N : ℕ) (i : (ℕ × ℕ) × Bool) :
    Continuous (atomEnergy N i) := by
  have hG : Continuous (G N) := (shiftSpectrum_cont (slab N)).norm.pow 2
  exact (hG.comp (continuous_const.add continuous_id)).mul ((atom_continuous N i).norm.pow 2)

theorem weighted_energy_pull {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1) :
    Menergy N Q L (major Q L) = ∑ i ∈ indices Q, ∫ β in -L..L, atomEnergy N i β := by
  let B : Finset ((ℕ × ℕ) × Bool) := indices Q
  let F : ℝ→ℝ := fun t => G N t*‖model N Q L t‖^2
  have hB : (↑B : Set ((ℕ × ℕ) × Bool)).Pairwise (fun i j => Disjoint (arc L i) (arc L j)) :=
    fun i hi j hj hij => arcs_disjoint hL hS hi hj hij
  change (∫ t in ⋃ i ∈ B,arc L i,F t)=_
  apply GBLinnikMajorAnalyticCompactGeometry.major_arc_union_integral _
    (fun i => (center i:ℝ)) hL hB
  · intro i hi
    have hc : Continuous (fun x : ℝ => G N x*‖atom N i (x-(center i:ℝ))‖^2) :=
      ((shiftSpectrum_cont (slab N)).norm.pow 2).mul
        (((atom_continuous N i).comp (continuous_id.sub continuous_const)).norm.pow 2)
    refine (hc.integrableOn_Icc (μ:=volume) (a:=(center i:ℝ)-L) (b:=(center i:ℝ)+L)).mono_set
      Ioc_subset_Icc_self |>.congr_fun (fun x hx => ?_) measurableSet_Ioc
    change G N x*‖atom N i (x-(center i:ℝ))‖^2=F x
    unfold F
    rw [model_of_mem_arc hL hS hi hx]
  · intro i hi β hβ
    have hmem : (center i:ℝ)+β∈arc L i := by
      change (center i:ℝ)-L < (center i:ℝ)+β ∧ (center i:ℝ)+β≤(center i:ℝ)+L
      exact ⟨by linarith [hβ.1],by linarith [hβ.2]⟩
    unfold F atomEnergy
    rw [model_of_mem_arc hL hS hi hmem, show (center i:ℝ)+β-(center i:ℝ)=β by ring]

set_option maxHeartbeats 3000000 in
theorem weighted_energy_tail {N Q : ℕ} {D : ℝ} (hK : 4≤slab N)
    (hL : 0≤D/(N:ℝ)) (hL2 : D/(N:ℝ)≤1/2) (hS : 8*(D/(N:ℝ))*(Q:ℝ)^2<1) :
    let L := D/(N:ℝ)
    completedEnergy N Q - fullTail N Q D ≤ Menergy N Q L (major Q L) := by
  intro L
  rw [weighted_energy_pull hL hS]
  have hG (x : ℝ) : G N x≤1 := by
    unfold G
    have ht := pow_le_pow_left₀ (norm_nonneg (shiftSpectrum (slab N) x))
      (GBLinnikMinor.norm_shift _ hK x) 2
    exact ht.trans_eq (by norm_num)
  let W := fun i : (ℕ × ℕ) × Bool => (∫ t in -(1/2:ℝ)..-L, ‖atom N i t‖^2) +
    (∫ t in L..1/2, ‖atom N i t‖^2)
  have hAtom (i : (ℕ × ℕ) × Bool) :
      (∫ t in -(1/2:ℝ)..1/2, atomEnergy N i t)
       - (∫ t in -L..L, atomEnergy N i t) ≤ W i := by
    have hc := atomEnergy_cont N i
    have hc' : Continuous (fun t => ‖atom N i t‖^2) := (atom_continuous N i).norm.pow 2
    have hf (t : ℝ) : atomEnergy N i t ≤ ‖atom N i t‖^2 :=
      mul_le_of_le_one_left (sq_nonneg _) (hG _)
    have hl := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : -(1/2:ℝ)≤-L)
      (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) (fun t _=>hf t)
    have hll : L ≤ (1/2:ℝ) := hL2
    have hr := intervalIntegral.integral_mono_on (μ:=volume) hll
      (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) (fun t _=>hf t)
    have h12 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.intervalIntegrable (-(1/2:ℝ)) (-L)) (hc.intervalIntegrable (-L) L)
    have h23 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.intervalIntegrable (-(1/2:ℝ)) L) (hc.intervalIntegrable L (1/2:ℝ))
    unfold W
    linarith only [h12,h23,hl,hr]
  have hSum := sum_le_sum (s:=indices Q) (fun i _ => hAtom i)
  rw [sum_sub_distrib,← completedEnergy] at hSum
  have hW : (∑ i ∈ indices Q,W i)=fullTail N Q D := by
    dsimp only [W]
    simp_rw [norm_atom]
    rw [regroup Q (fun k _ =>
      (∫ β in -(1/2:ℝ)..-L, ‖moebiusRatio k*discreteMain N β‖^2) +
      (∫ β in L..1/2, ‖moebiusRatio k*discreteMain N β‖^2))]
    unfold fullTail
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold tailModel
    rw [Finset.sum_add_distrib]
    congr 1 <;> symm <;> apply intervalIntegral.integral_finsetSum <;> intro a ha
    all_goals
      have cc : Continuous (fun β => ‖atom N ((2*j.val+1,0),false) β‖^2) :=
        (atom_continuous N _).norm.pow 2
      simpa only [norm_atom] using cc.intervalIntegrable _ _
  rw [hW] at hSum
  linarith only [hSum]

#print axioms weighted_energy_tail
end GBLinnikWeightedModelEnergy
