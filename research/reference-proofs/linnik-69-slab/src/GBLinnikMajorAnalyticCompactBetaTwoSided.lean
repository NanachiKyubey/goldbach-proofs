import GBLinnikMajorAnalyticCompactBetaIntegral
import GBLinnikMajorAnalyticCompactPrimePower

open MeasureTheory Finset Complex
open scoped ComplexConjugate
namespace GBLinnikMajorAnalyticCompactBetaTwoSided
open GBLinnikMajorAnalyticCompactBetaIntegral
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactPrimePower (wave_conj)
open GBLinnikFourier

lemma disc_conj (N : ℕ) (β : ℝ) : discreteMain N (-β)=conj (discreteMain N β) := by
  unfold discreteMain
  simp_rw [map_sum,map_mul,wave_conj,Complex.conj_ofReal]
  apply sum_congr rfl
  intro n _
  apply congrArg (fun z : ℂ => ((Real.sin (Real.pi*((n+1:ℕ):ℝ)/N)^2:ℝ):ℂ)*z)
  unfold wave
  apply congrArg Complex.exp
  push_cast
  ring

lemma disc_square_even (N : ℕ) (β : ℝ) : ‖discreteMain N (-β)‖^2=‖discreteMain N β‖^2 := by
  rw [disc_conj,Complex.norm_conj]

theorem normalized_two_sided_tail {N : ℕ} (hN : 10^20≤N) {D : ℝ} (hD : 1<D)
    (hδ : D/(N:ℝ)≤1/10) :
    ((∫ β in -(1/2:ℝ)..-(D/(N:ℝ)), ‖discreteMain N β‖^2)+
       (∫ β in D/(N:ℝ)..1/2, ‖discreteMain N β‖^2))/((3:ℝ)*N/8) ≤
      1.15*4/(15*Real.pi^2*(1-1/D^2)^2*D^5)+10^(-30:ℤ) := by
  have he := intervalIntegral.integral_comp_neg (fun β : ℝ => ‖discreteMain N β‖^2)
    (a:=D/(N:ℝ)) (b:=1/2)
  simp_rw [disc_square_even N] at he
  rw [← he,← two_mul]
  exact normalized_doubled_tail hN hD hδ

end GBLinnikMajorAnalyticCompactBetaTwoSided
#print axioms GBLinnikMajorAnalyticCompactBetaTwoSided.normalized_two_sided_tail
