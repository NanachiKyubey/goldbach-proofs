import LinnikMajorIndex
import GBLinnikMajorAnalyticCompactRowsTail

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactGeometry (major_arc_union_integral)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
noncomputable section

def phase (i : (ℕ × ℕ) × Bool) : ℂ := if i.2 then -1 else 1

def atom (N : ℕ) (i : (ℕ × ℕ) × Bool) (β : ℝ) : ℂ :=
  phase i*(moebiusRatio i.1.1*discreteMain N β)

def model (N Q : ℕ) (L α : ℝ) : ℂ :=
  ∑ i ∈ indices Q, (arc L i).indicator (fun x => atom N i (x-(center i:ℝ))) α

lemma atom_continuous (N : ℕ) (i : (ℕ × ℕ) × Bool) : Continuous (atom N i) := by
  unfold atom
  apply Continuous.mul continuous_const
  apply Continuous.mul continuous_const
  unfold discreteMain
  apply continuous_finsetSum
  intro n _
  unfold GBLinnikFourier.wave
  fun_prop

lemma model_measurable (N Q : ℕ) (L : ℝ) : Measurable (model N Q L) := by
  unfold model
  apply Finset.measurable_sum
  intro i _
  apply Measurable.indicator _ measurableSet_Ioc
  exact ((atom_continuous N i).comp (continuous_id.sub continuous_const)).measurable

lemma measurable_major (Q : ℕ) (L : ℝ) : MeasurableSet (major Q L) :=
  MeasurableSet.biUnion (indices Q).countable_toSet (fun _ _ => measurableSet_Ioc)

lemma model_of_mem_arc {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1)
    {i : (ℕ × ℕ) × Bool} (hi : i∈indices Q) {x : ℝ} (hx : x∈arc L i) :
    model N Q L x=atom N i (x-(center i:ℝ)) := by
  unfold model
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => ?_),Set.indicator_of_mem hx]
  apply Set.indicator_of_notMem
  intro hz
  exact Set.disjoint_left.mp (arcs_disjoint hL hS hi hj (Ne.symm hji)) hx hz

lemma oddLambda_continuous (N : ℕ) : Continuous (oddLambda N) := by
  have he : oddLambda N = fun β =>
      ∑ n ∈ Ico 1 (N+1), if Odd n then
        GBLinnikMajorAnalyticCompactGauss.sineCoeff N n*GBLinnikFourier.wave (n:ℤ) β else 0 :=
    funext (oddLambda_eq N)
  rw [he]
  apply continuous_finsetSum
  intro n _
  by_cases hn : Odd n
  · simp only [if_pos hn]
    apply continuous_const.mul
    unfold GBLinnikFourier.wave
    fun_prop
  · simp only [if_neg hn]
    exact continuous_const

lemma lambda_at_center (N : ℕ) (i : (ℕ × ℕ) × Bool) (β : ℝ) :
    oddLambda N ((center i:ℝ)+β) = phase i*oddLambda N ((base i.1:ℝ)+β) := by
  rcases i with ⟨j,b⟩
  cases b
  · simp [LinnikMajorIndex.center,phase]
  · simp only [LinnikMajorIndex.center,phase,Prod.snd,ite_true,neg_one_mul]
    unfold twin
    split
    · push_cast
      rw [show (base j:ℝ)+1/2+β=(base j:ℝ)+β+1/2 by ring,oddLambda_half]
    · push_cast
      have he := oddLambda_half N ((base j:ℝ)-1/2+β)
      rw [show (base j:ℝ)-1/2+β+1/2=(base j:ℝ)+β by ring] at he
      rw [he,neg_neg]

lemma norm_atom (N : ℕ) (i : (ℕ × ℕ) × Bool) (β : ℝ) :
    ‖atom N i β‖ = ‖moebiusRatio i.1.1*discreteMain N β‖ := by
  unfold atom phase
  split <;> simp

lemma norm_center_diff (N : ℕ) (i : (ℕ × ℕ) × Bool) (β : ℝ) :
    ‖oddLambda N ((center i:ℝ)+β)-atom N i β‖ =
      ‖oddLambda N ((base i.1:ℝ)+β)-moebiusRatio i.1.1*discreteMain N β‖ := by
  rw [lambda_at_center]
  unfold atom
  rw [← mul_sub,norm_mul]
  have he : ‖phase i‖=1 := by unfold phase; split <;> simp
  rw [he,one_mul]

lemma local_integrable {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1)
    (i : (ℕ × ℕ) × Bool) (hi : i∈indices Q) (S : ℝ→ℂ) (hC : Continuous S) :
    IntegrableOn (fun x => ‖S x-model N Q L x‖^2) (arc L i) := by
  have hcc : Continuous (fun x => ‖S x-atom N i (x-(center i:ℝ))‖^2) :=
    (hC.sub ((atom_continuous N i).comp (continuous_id.sub continuous_const))).norm.pow 2
  have h := hcc.integrableOn_Icc (μ:=volume) (a:=(center i:ℝ)-L) (b:=(center i:ℝ)+L)
  have h' : IntegrableOn (fun x => ‖S x-atom N i (x-(center i:ℝ))‖^2) (arc L i) :=
    h.mono_set Ioc_subset_Icc_self
  refine h'.congr_fun (fun x hx => ?_) measurableSet_Ioc
  rw [model_of_mem_arc hL hS hi hx]

theorem major_error_flat {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1) :
    (∫ x in major Q L, ‖oddLambda N x-model N Q L x‖^2) =
      ∑ i ∈ indices Q, ∫ β in -L..L,
        ‖oddLambda N ((base i.1:ℝ)+β)-moebiusRatio i.1.1*discreteMain N β‖^2 := by
  apply major_arc_union_integral _ (fun i => (center i:ℝ)) hL (arcs_disjoint hL hS)
  · exact fun i hi => local_integrable hL hS i hi _ (oddLambda_continuous N)
  · intro i hi β hβ
    have hx : (center i:ℝ)+β∈arc L i := by
      change (center i:ℝ)-L < (center i:ℝ)+β ∧ (center i:ℝ)+β≤(center i:ℝ)+L
      exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    rw [model_of_mem_arc hL hS hi hx,
      show (center i:ℝ)+β-(center i:ℝ)=β by ring,norm_center_diff]

theorem major_model_flat {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1) :
    (∫ x in major Q L, ‖model N Q L x‖^2) =
      ∑ i ∈ indices Q, ∫ β in -L..L, ‖moebiusRatio i.1.1*discreteMain N β‖^2 := by
  apply major_arc_union_integral _ (fun i => (center i:ℝ)) hL (arcs_disjoint hL hS)
  · intro i hi
    simpa only [Pi.zero_apply,zero_sub,norm_neg,LinnikMajorIndex.arc] using
      local_integrable (N:=N) hL hS i hi (0:ℝ→ℂ) continuous_zero
  · intro i hi β hβ
    have hx : (center i:ℝ)+β∈arc L i := by
      change (center i:ℝ)-L < (center i:ℝ)+β ∧ (center i:ℝ)+β≤(center i:ℝ)+L
      exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    rw [model_of_mem_arc hL hS hi hx,
      show (center i:ℝ)+β-(center i:ℝ)=β by ring,norm_atom]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.major_error_flat
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.major_model_flat
