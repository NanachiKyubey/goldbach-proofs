import GBLinnikMajorAnalyticContourActualResolvent
import Mathlib.NumberTheory.ZetaValues

open Complex Set Filter
namespace GBLinnikMajorAnalyticContourDigammaDiff
open GBLinnikWeilDigammaActual GBLinnikWeilDigammaBound
noncomputable section

/-- Exact positive-real increment bound for the full complex digamma,
uniform in imaginary part. The n=0 term is separated, and the remaining
sum is bounded by the exact Basel sum. -/
theorem digamma_increment_bound {s : ℂ} {a δ : ℝ}
    (ha : 0<a) (hs : a≤s.re) (hδ : 0≤δ) :
    ‖digamma (s+(δ:ℂ))-digamma s‖ ≤
      δ*(1/(a*(a+δ))+Real.pi^2/6) := by
  let t : ℂ := s+(δ:ℂ)
  have hs' : 0<s.re := ha.trans_le hs
  have ht : 0<t.re := by unfold t; simp [add_re]; linarith
  have hS := summable_norm_iff.mp (summable_coeff_norm s hs')
  have hT := summable_norm_iff.mp (summable_coeff_norm t ht)
  have hE : digamma t-digamma s = ∑' n, (coeff t n-coeff s n) := by
    rw [hT.tsum_sub hS,coeff_sum t ht,coeff_sum s hs']
    ring
  let f (n : ℕ) := coeff t n-coeff s n
  have h0 (n : ℕ) :
      ‖f n‖ = δ/(‖(n:ℂ)+s‖*‖(n:ℂ)+t‖) := by
    have ha' : (n:ℝ)+a ≤ ‖(n:ℂ)+s‖ := by
      have h := Complex.re_le_norm ((n:ℂ)+s)
      simp only [add_re,natCast_re] at h
      linarith
    have ht' : (n:ℝ)+a+δ ≤ ‖(n:ℂ)+t‖ := by
      have h := Complex.re_le_norm ((n:ℂ)+t)
      simp only [t,add_re,natCast_re,ofReal_re] at h
      linarith
    have h1 : (n:ℂ)+s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ha')
    have h2 : (n:ℂ)+t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ht')
    have he : f n = (δ:ℂ)/(((n:ℂ)+s)*((n:ℂ)+t)) := by
      unfold f coeff
      rw [show (((n:ℂ)+1)⁻¹-((n:ℂ)+t)⁻¹)-(((n:ℂ)+1)⁻¹-((n:ℂ)+s)⁻¹) =
          ((n:ℂ)+s)⁻¹-((n:ℂ)+t)⁻¹ by ring]
      field_simp [h1,h2]
      unfold t
      ring
    rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
  have hZ : ‖f 0‖≤ δ/(a*(a+δ)) := by
    rw [h0]
    norm_num
    have hA := hs.trans (Complex.re_le_norm s)
    have hB : a+δ≤‖t‖ := by
      have h := Complex.re_le_norm t
      simp only [t,add_re,ofReal_re] at h
      linarith
    apply div_le_div_of_nonneg_left hδ (by positivity)
    exact mul_le_mul hA hB (by positivity) (norm_nonneg _)
  have hTail (n : ℕ) : ‖f (n+1)‖≤ δ*(1/((n+1:ℕ):ℝ)^2) := by
    rw [h0,← mul_div_assoc,mul_one]
    have hp : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    apply div_le_div_of_nonneg_left hδ (by positivity)
    rw [pow_two]
    have hs₀ := Complex.re_le_norm (((n+1:ℕ):ℂ)+s)
    have ht₀ := Complex.re_le_norm (((n+1:ℕ):ℂ)+t)
    simp only [add_re,natCast_re,t,ofReal_re] at hs₀ ht₀
    exact mul_le_mul (by linarith) (by linarith) hp.le (norm_nonneg _)
  have hsF : Summable (fun n => ‖f n‖) := (hT.sub hS).norm
  have hBas := hasSum_zeta_two
  have hB₁ : Summable (fun n : ℕ => 1/((n+1:ℕ):ℝ)^2) := (summable_nat_add_iff 1).2 hBas.summable
  have hB₂ : (∑' n:ℕ, 1/((n+1:ℕ):ℝ)^2)=Real.pi^2/6 := by
    have hh := hBas.summable.tsum_eq_zero_add
    rw [hBas.tsum_eq] at hh
    simpa using hh.symm
  have he' : digamma t-digamma s = ∑' n, f n := hE
  rw [he']
  apply (norm_tsum_le_tsum_norm hsF).trans
  rw [hsF.tsum_eq_zero_add]
  calc
    _ ≤ δ/(a*(a+δ)) + ∑' n, δ*(1/((n+1:ℕ):ℝ)^2) :=
      add_le_add hZ (((summable_nat_add_iff 1).2 hsF).tsum_le_tsum hTail (hB₁.mul_left δ))
    _ = _ := by rw [tsum_mul_left,hB₂]; ring

end
end GBLinnikMajorAnalyticContourDigammaDiff
#print axioms GBLinnikMajorAnalyticContourDigammaDiff.digamma_increment_bound
