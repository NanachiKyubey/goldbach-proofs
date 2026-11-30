import GBLinnikMajorAnalyticContourLeftNorm

open Complex Set
noncomputable section
namespace GBLinnikSelbergHorizontalGamma
set_option maxHeartbeats 900000
open GBLinnikMajorAnalyticContourLeftNorm GBLinnikMajorAnalyticContourDigammaDiff
open GBLinnikMajorAnalyticGlobalRow
open GBLinnikWeilRightDecomp
open GBLinnikMajorAnalyticContourXiArch
lemma gamma_factor_difference {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hs : σ∈Icc (1/4:ℝ) 2) :
    ‖logDeriv χ.gammaFactor (point (5/2) t)-logDeriv χ.gammaFactor (point σ t)‖ ≤ 6 := by
  classical
  let P : ℂ := if χ.Even then 0 else 1
  let w := (point σ t+P)/2
  let u := (point (5/2) t+P)/2
  have hP : 0≤P.re := by unfold P; split_ifs <;> norm_num
  let D : ℝ := (5/2-σ)/2
  have hD : 0<D := by unfold D; linarith [hs.2]
  have hD' : D≤9/8 := by unfold D; linarith [hs.1]
  have he : u=w+(D:ℂ) := by
    unfold u w point D
    push_cast
    ring
  have hw : (1/8:ℝ)≤w.re := by
    dsimp [w]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,div_ofReal_re,add_re,point_re]
    linarith [hs.1]
  have h := digamma_increment_bound (s:=w) (a:=1/8) (δ:=D) (by norm_num) hw hD.le
  rw [← he] at h
  have hB : D*(1/((1/8)*(1/8+D))+Real.pi^2/6) ≤ 12 := by
    have hinv : D/((1/8)*(1/8+D)) ≤ 8 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    have hh : D*(Real.pi^2/6) ≤ 4 := by
      calc
        _ ≤ (9/8:ℝ)*((3.15:ℝ)^2/6) := by gcongr
        _ ≤ _ := by norm_num
    rw [div_eq_mul_inv] at hinv
    rw [mul_add, one_div]
    linarith
  rw [logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by rw [point_re]; norm_num)),
    logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by rw [point_re]; linarith [hs.1]))]
  change ‖(-Complex.log (Real.pi:ℂ)+digamma u)/2-(-Complex.log (Real.pi:ℂ)+digamma w)/2‖ ≤ 6
  rw [← sub_div,norm_div,norm_ofNat]
  have heq : -Complex.log (Real.pi:ℂ)+digamma u-
      (-Complex.log (Real.pi:ℂ)+digamma w) = digamma u-digamma w := by ring
  rw [heq]
  linarith [(h.trans hB)]


end GBLinnikSelbergHorizontalGamma
#print axioms GBLinnikSelbergHorizontalGamma.gamma_factor_difference
