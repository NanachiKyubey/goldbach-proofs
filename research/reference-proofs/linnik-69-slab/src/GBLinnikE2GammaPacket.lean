import GBLinnikE2ActualCover
import GBLinnikMajorAnalyticCriticalGamma

open Complex Real
noncomputable section
namespace GBLinnikE2GammaPacket
open GBLinnikMajorAnalyticCriticalGamma GBLinnikMajorAnalyticAmplitude
open GBLinnikMajorAnalyticLogAngle GBLinnikMajorAnalyticWindowFrozen
open GBLinnikE2ActualCover

def common (z : ℂ) : ℂ :=
  Complex.exp (-(z.arg:ℂ)*Complex.I/2) * Complex.exp (-(Real.log ‖z‖:ℂ)/2)

lemma common_norm_sq (z : ℂ) (hz : z ≠ 0) :
    ‖common z‖^2 = ‖z‖⁻¹ := by
  unfold common
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (-(z.arg:ℂ)*Complex.I/2).re=0 := by
    rw [Complex.div_ofNat_re]
    simp
  have h2 : (-(Real.log ‖z‖:ℂ)/2).re= -Real.log ‖z‖/2 := by
    rw [Complex.div_ofNat_re]
    simp
  rw [h1,h2,Real.exp_zero,one_mul,← Real.exp_nat_mul]
  rw [show (↑(2:ℕ):ℝ)*(-Real.log ‖z‖/2)= -Real.log ‖z‖ by push_cast; ring,
    Real.exp_neg,Real.exp_log (norm_pos_iff.mpr hz)]

lemma packet_term (z : ℂ) (hz : z ≠ 0) (ε γ lam v : ℝ) (hlam : 0<lam)
    (hn : ‖z‖=lam*Real.exp v) (ha : z.arg=ε*theta v) :
    Complex.Gamma (rho γ)*z^(-rho γ) =
      common z*(phase (-γ) (Real.log lam) * amp ε γ v*phase (-γ) v) := by
  rw [gammaKernel_factor hz]
  unfold common amp phase
  have hL : Real.log ‖z‖ = Real.log lam+v := by
    rw [hn,Real.log_mul hlam.ne' (Real.exp_pos _).ne',Real.log_exp]
  -- Rewrite the logarithm only in the phase, not the common factor.
  have hp :
    Complex.exp (-((γ*Real.log ‖z‖:ℝ):ℂ)*Complex.I) =
      Complex.exp (((-γ*Real.log lam:ℝ):ℂ)*Complex.I) *
      Complex.exp (((-γ*v:ℝ):ℂ)*Complex.I) := by
    rw [hL,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he :
      Complex.exp (((γ*z.arg:ℝ):ℂ)) = (Real.exp (ε*γ*theta v):ℂ) := by
    rw [ha, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hp,he]
  ring

lemma phase_norm (γ v : ℝ) : ‖phase γ v‖=1 := by
  unfold phase
  have h : ((γ*v:ℝ)*(Complex.I:ℂ)) = ((γ*v:ℝ):ℂ)*Complex.I := rfl
  rw [h,Complex.norm_exp_ofReal_mul_I]

/-- Exact normalized decomposition of the actual Gamma residue packet.
The arbitrary coefficients account for the analytic zero multiplicity indexing
and the unit normalization phase; no numerical estimate is assumed. -/
theorem packet_norm_sq {ι : Type*} (z : ℂ) (hz : z≠0)
    (ε lam v : ℝ) (hlam : 0<lam) (hn : ‖z‖=lam*Real.exp v) (ha : z.arg=ε*theta v)
    (γ : ι → ℝ) (c : ι → ℂ) :
    ‖∑' i, c i*(Complex.Gamma (rho (γ i))*z^(-rho (γ i)))‖^2 =
      (lam⁻¹*Real.exp (-v)) *
        ‖∑' i, (c i*phase (-γ i) (Real.log lam))*amp ε (γ i) v*phase (-γ i) v‖^2 := by
  have he (i : ι) :
      c i*(Complex.Gamma (rho (γ i))*z^(-rho (γ i))) =
      common z*((c i*phase (-γ i) (Real.log lam))*amp ε (γ i) v*phase (-γ i) v) := by
    rw [packet_term z hz ε (γ i) lam v hlam hn ha]
    ring
  simp_rw [he,tsum_mul_left,norm_mul,mul_pow,common_norm_sq z hz,hn,mul_inv_rev,Real.exp_neg]
  ring

#print axioms packet_norm_sq
end GBLinnikE2GammaPacket
