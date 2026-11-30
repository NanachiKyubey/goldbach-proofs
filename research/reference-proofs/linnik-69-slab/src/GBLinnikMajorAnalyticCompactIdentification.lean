import GBLinnikMajorAnalyticCompactTransfer
import GBLinnikMajorAnalyticCompactGamma

open Complex MeasureTheory Set Classical
namespace GBLinnikMajorAnalyticCompactIdentification
open GBLinnikMajorAnalyticCompactTransfer
open GBLinnikMajorAnalyticCompactGamma
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikLaplaceParameter
open GBLinnikE2SignedGamma (Z)
open GBLinnikWeilDirichletPrime (c)
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticFourierTransfer (damped)

noncomputable section

lemma angle_eq {N : ℕ} (hN : 0<N) (β v : ℝ) :
    z N ((N:ℝ)*β) v = Z ((6/5:ℝ)/N) (frequency ((6/5:ℝ)/N) β v) := by
  unfold z Z frequency shiftRate
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp [hn]
  <;> ring

lemma shifted_sum (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hN : 0<N) (δ v : ℝ) :
    (∑' n : ℕ, coef q χ n * Complex.exp (-(z N δ v*(n:ℂ)))) =
    ∑' n : ℕ, c χ n * Complex.exp (-((n+1:ℕ):ℂ)*z N δ v) := by
  let f := fun n : ℕ => coef q χ n * Complex.exp (-(z N δ v*(n:ℂ)))
  have hh : Summable (fun n : ℕ => ‖damped (6/5) N (coef q χ) (δ+v) n‖) := by
    simp_rw [GBLinnikMajorAnalyticFourierTransfer.damped_norm]
    exact coeff_summable _ (by norm_num) N hN q χ
  have hf : Summable f := by
    simp_rw [damped_eq] at hh
    exact hh.of_norm
  change ∑' n, f n = _
  rw [hf.tsum_eq_zero_add]
  have hZ : f 0=0 := by simp [f, coef]
  rw [hZ,zero_add]
  apply tsum_congr
  intro n
  unfold f coef c
  push_cast
  ring_nf

lemma pole_eq {w : ℂ} (hw : 0<w.re) : K w 1 = w⁻¹ := by
  unfold K
  rw [Complex.Gamma_one, mul_one]
  norm_num [Complex.cpow_neg, Complex.cpow_one]

/-- Exact weighted compact residual evaluated at β, using precisely the
Laplace model and the frequency used in the quantitative Γ convolution. -/
theorem centered_transfer (N q : ℕ) [NeZero q] (hN : 0<N)
    (χ : DirichletCharacter ℂ q) (β : ℝ) :
    let lam : ℝ := (6/5)/N
    let w := fun v => Z lam (frequency lam β v)
    let R := fun v => (∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*w v)) -
        if χ=1 then (w v)⁻¹ else 0
    Integrable (fun v => GBLinnikLaplaceTail.kernel (6/5) v * R v) ∧
    (∫ v, GBLinnikLaplaceTail.kernel (6/5) v *
      ((∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*w v)) -
        if χ=1 then (w v)⁻¹ else 0)) =
      compact N q χ β - (if χ=1 then (N:ℂ)*main ((N:ℝ)*β) else 0) := by
  classical
  intro lam w R
  have h := residual_transfer_integrable N hN q χ ((N:ℝ)*β)
  unfold GBLinnikMajorAnalyticCompactTransfer.residual at h
  simp_rw [shifted_sum N q χ hN, angle_eq hN] at h
  have hQ : (N:ℝ)*β/N=β := by
    have hh : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    field_simp
  simpa only [hQ,R] using h

end
end GBLinnikMajorAnalyticCompactIdentification
#print axioms GBLinnikMajorAnalyticCompactIdentification.centered_transfer
