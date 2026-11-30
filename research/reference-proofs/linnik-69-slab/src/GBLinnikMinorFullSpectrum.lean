import GBLinnikMinorGlobalPointwise
import GBLinnikMGlobMinorDomain
import GBLinnikMajorAnalyticCompactTransfer
import GBLinnikCompactFullL1
import GBLinnikCircle

open Real Finset Set MeasureTheory
open scoped ArithmeticFunction FourierTransform
noncomputable section
namespace GBLinnikMinorFullSpectrum
open GBLinnikMinorGlobalPointwise GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactTransfer GBLinnikMajorAnalyticFourierTransfer
open GBLinnikMajorAnalyticFourierTaper GBLinnikMajorAnalyticLaplace
open GBLinnikCircle GBLinnikFourier
open GBLinnikMinorNonunitLaplace (vonMangoldt_le_nat)

def coeff (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

theorem coeff_exp_summable (N : ℕ) (hN : 0 < N) :
    Summable (fun n : ℕ => ‖coeff n‖*Real.exp (-(6/5)*((n:ℝ)/(N:ℝ)))) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hR : ‖Real.exp (-(6/5)/(N:ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hn
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hR).summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
  intro n
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    ← Real.exp_nat_mul]
  rw [show (n:ℝ)*(-(6/5)/(N:ℝ)) = -(6/5)*((n:ℝ)/(N:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_nat n) (Real.exp_nonneg _)

theorem damped_matches (N : ℕ) (hN : 0 < N) (θ v : ℝ) :
    (∑' n : ℕ, damped (6/5) N coeff ((N:ℝ)*θ+v) n) = S (Yof N) (shifted N θ v) := by
  unfold S
  apply tsum_congr
  intro n
  unfold damped coeff param step Yof shifted
  congr 2
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp
  <;> ring

theorem transfer_spectrum (N : ℕ) (hN : 0 < N) (θ : ℝ) :
    (∫ v, kern v*S (Yof N) (shifted N θ v)) =
      primeSpectrum N ArithmeticFunction.vonMangoldt θ := by
  have h := transfer_finite (6/5) (by norm_num) N hN coeff ((N:ℝ)*θ) (coeff_exp_summable N hN)
  simp_rw [fourier_eq_factored_kernel (6/5) _ (by norm_num), damped_matches N hN θ] at h
  refine h.trans ?_
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold primeSpectrum GBLinnikCircle.spectrum
  apply Finset.sum_congr rfl
  intro n _
  rw [show (N:ℝ)*θ/(N:ℝ)=θ by field_simp]
  unfold sineCoeff coeff
  push_cast
  ring

theorem measurable_S (Y : ℝ) : Measurable (S Y) := by
  unfold S
  apply Measurable.tsum
  intro n
  exact (show Continuous (fun θ : ℝ => (ArithmeticFunction.vonMangoldt n:ℂ) *
    Complex.exp (-((n:ℝ)/Y:ℝ)+2*(π:ℂ)*Complex.I*(n:ℂ)*(θ:ℂ))) by fun_prop).measurable

theorem norm_conv_error (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143) (θ : ℝ) :
    ‖primeSpectrum N ArithmeticFunction.vonMangoldt θ - ∫ v, kern v*globalPole N (shifted N θ v)‖ ≤
      2.081*((0.758051+largeCoef N+shoulderCoef N)*scale N) := by
  have hn : 0 < N := by omega
  let R := (0.758051+largeCoef N+shoulderCoef N)*scale N
  let F := fun v : ℝ => S (Yof N) (shifted N θ v) - globalPole N (shifted N θ v)
  have hF (v : ℝ) : ‖F v‖ ≤ R := unweighted_error hGRH hN hmax _
  have hR : 0 ≤ R := (norm_nonneg _).trans (hF 0)
  have hk := GBLinnikLaplaceTail.kernel_integrable (6/5) (by norm_num)
  have hm : Measurable (fun v => shifted N θ v) := by unfold shifted; fun_prop
  have hme : Measurable F := ((measurable_S _).comp hm).sub ((global_measurable hN).comp hm)
  have hi : Integrable (fun v => kern v*F v) :=
    (hk.norm.mul_const R).mono' (hk.aestronglyMeasurable.mul hme.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hF v) (norm_nonneg _))
  have hP := global_shift_integrable hN θ
  have hS : Integrable (fun v => kern v*S (Yof N) (shifted N θ v)) := by
    have he : (fun v => kern v*S (Yof N) (shifted N θ v)) =
        fun v => kern v*F v + kern v*globalPole N (shifted N θ v) := by
      funext v
      unfold F
      ring
    rw [he]
    exact hi.add hP
  have hEq : (∫ v, kern v*F v) =
      primeSpectrum N ArithmeticFunction.vonMangoldt θ - ∫ v, kern v*globalPole N (shifted N θ v) := by
    simp only [F,mul_sub]
    rw [integral_sub hS hP,transfer_spectrum N hn θ]
  rw [← hEq]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono hi.norm (hk.norm.mul_const R) (fun v => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF v) (norm_nonneg _))
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right GBLinnikCompactL1.kernel_l1_numeric hR)

theorem tapered_minor (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    {θ Q0 D : ℝ} (hQ0 : 0<Q0) (hD : 16≤D) (hsep : 8*(D/(N:ℝ))*Q0^2<1)
    (hθ : θ∈Ioc (-(D/(N:ℝ))) (1-D/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major ⌊Q0⌋₊ (D/(N:ℝ))) :
    ‖primeSpectrum N ArithmeticFunction.vonMangoldt θ‖ ≤
      2.081*((0.758051+largeCoef N+shoulderCoef N)*scale N) +
      (max (7*(N:ℝ)/(2*Q0)) ((N:ℝ)/(2*π*D*(D^2-1))) +
      (14*Qglob N/π)*2.081 +
      (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2)) := by
  let P := ∫ v, kern v*globalPole N (shifted N θ v)
  have h := norm_conv_error hGRH hN hmax θ
  have hg := convolved_global_actual_minor hN hmax hQ0 hD hsep hθ hminor
  have ht : ‖primeSpectrum N ArithmeticFunction.vonMangoldt θ‖ ≤
      ‖primeSpectrum N ArithmeticFunction.vonMangoldt θ-P‖+‖P‖ := by
    calc
      _ = ‖(primeSpectrum N ArithmeticFunction.vonMangoldt θ-P)+P‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  exact ht.trans (add_le_add h hg)

#print axioms tapered_minor
end GBLinnikMinorFullSpectrum
