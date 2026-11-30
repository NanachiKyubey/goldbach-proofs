import GBLinnikMajorAnalyticCompactBetaTwoSided
import GBLinnikMajorAnalyticCompactModelEnergy

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactWeightedTail
open GBLinnikMajorAnalyticCompactModelEnergy
open GBLinnikMajorAnalyticCompactBetaTwoSided
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
noncomputable section

def betaUnit (D : ℝ) : ℝ :=
  1.15*4/(15*Real.pi^2*(1-1/D^2)^2*D^5)+10^(-30:ℤ)

def tailModel {q N : ℕ} (D : ℝ) (s : Finset (ZMod q)) : ℝ :=
  (∫ β in -(1/2:ℝ)..-(D/(N:ℝ)), ∑ _a ∈ s, ‖moebiusRatio q*discreteMain N β‖^2) +
  (∫ β in D/(N:ℝ)..1/2, ∑ _a ∈ s, ‖moebiusRatio q*discreteMain N β‖^2)

theorem tail_per_q {q N : ℕ} [NeZero q] (s : Finset (ZMod q))
    (hs : ∀ a∈s, a.val.Coprime q) (hN : 10^20≤N) {D : ℝ} (hD : 1<D)
    (hδ : D/(N:ℝ)≤1/10) :
    tailModel (N:=N) D s/((3:ℝ)*N/8) ≤ modelWeight q*betaUnit D := by
  let F (β : ℝ) := ‖discreteMain N β‖^2
  let P := (∫ β in -(1/2:ℝ)..-(D/(N:ℝ)), F β)+(∫ β in D/(N:ℝ)..1/2, F β)
  let C := (s.card:ℝ)*‖moebiusRatio q‖^2
  have hc : 0≤C := by unfold C; positivity
  have hL : D/(N:ℝ)≤1/2 := by linarith
  have hp : 0≤P := by
    unfold P
    exact add_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
      (intervalIntegral.integral_nonneg hL (fun _ _ => sq_nonneg _))
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hv : P/((3:ℝ)*N/8)≤betaUnit D := normalized_two_sided_tail hN hD hδ
  have hw := reduced_model_coeff s hs
  have hm : 0≤modelWeight q := by unfold modelWeight; split_ifs <;> positivity
  have ht : tailModel (N:=N) D s = C*P := by
    unfold tailModel C P F
    simp_rw [sum_const,nsmul_eq_mul,norm_mul,mul_pow,← mul_assoc,intervalIntegral.integral_const_mul]
    ring
  rw [ht]
  have hz := mul_le_mul hw hv (div_nonneg hp (by positivity)) hm
  rw [← mul_div_assoc] at hz
  exact hz

theorem tail_odd_twins {N Q : ℕ} (hN : 10^20≤N) {D : ℝ} (hD : 1<D)
    (hδ : D/(N:ℝ)≤1/10)
    (s : ∀ j : Fin ((Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1)) :
    2*(∑ j, tailModel (N:=N) D (s j))/((3:ℝ)*N/4) ≤
      (∑ j : Fin ((Q+1)/2),modelWeight (2*j.val+1))*betaUnit D := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h (j : Fin ((Q+1)/2)) : tailModel (N:=N) D (s j)/((3:ℝ)*N/8) ≤
      modelWeight (2*j.val+1)*betaUnit D := by
    haveI : NeZero (2*j.val+1) := ⟨by omega⟩
    exact tail_per_q (s j) (hs j) hN hD hδ
  have he := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [← sum_div,← sum_mul] at he
  convert he using 1
  field_simp
  <;> ring

end
end GBLinnikMajorAnalyticCompactWeightedTail
#print axioms GBLinnikMajorAnalyticCompactWeightedTail.tail_odd_twins
