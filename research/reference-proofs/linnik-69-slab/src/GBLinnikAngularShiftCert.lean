import GBLinnikAngularRotationFixed
import GBLinnikOddCirclePeriod

open Finset Real
noncomputable section
namespace GBLinnikAngularShiftCert
open GBLinnikAngularRotationCert GBLinnikAngularRotationFixed GBLinnikCircle GBLinnikFourier

private lemma u_eq (q : ℕ) : u q = Complex.exp (((2*π/(q:ℝ):ℝ):ℂ)*Complex.I) := by
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re (2*π/(q:ℝ))).symm
  · exact (Complex.exp_ofReal_mul_I_im (2*π/(q:ℝ))).symm

private lemma u_pow_q {q : ℕ} (hq : 0<q) : u q ^ q = 1 := by
  rw [u_eq,←Complex.exp_nat_mul]
  have hn : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
  have he : (q:ℂ)*(((2*π/(q:ℝ):ℝ):ℂ)*Complex.I) = 2*(π:ℂ)*Complex.I := by
    push_cast
    field_simp
  rw [he,← one_mul (2*(π:ℂ)*Complex.I)]
  exact Complex.exp_nat_mul_two_pi_mul_I 1

private lemma u_pow_mod {q : ℕ} (hq : 0<q) (n : ℕ) : u q ^ (n%q) = u q ^ n := by
  conv_rhs => rw [←Nat.mod_add_div n q]
  rw [pow_add,pow_mul,u_pow_q hq,one_pow,mul_one]

private lemma wave_eq {q : ℕ} (hq : 0<q) (a n : ℕ) :
    wave (n:ℤ) ((a:ℝ)/q) = u q ^ (a*n) := by
  rw [u_eq,←Complex.exp_nat_mul]
  unfold wave
  congr 1
  push_cast
  ring

def shiftApprox (K q a : ℕ) : ℂ :=
  ∑ i : Fin K, (GBLinnikWeights.weight K i:ℂ) *
    asComplex (run q ((a*2^(i.val+1))%q))

theorem shiftApprox_sound {K a q : ℕ} (hK : 4≤K) (hq : 3≤q) (hQ : q≤2000) :
    ‖shiftApprox K q a - shiftSpectrum K ((a:ℝ)/q)‖≤8*(q:ℝ)/scale := by
  unfold shiftApprox shiftSpectrum GBLinnikCircle.spectrum
  have hPos : 0<q := by omega
  apply weighted_error _ (GBLinnikWeights.weight K) (fun i _ => GBLinnikWeights.weight_nonneg K i)
    (GBLinnikWeights.weight_sum_one K hK)
  intro i hi
  let b := a*2^(i.val+1)
  change ‖asComplex (run q (b%q))-wave (((2^(i.val+1):ℕ):ℤ)) ((a:ℝ)/q)‖≤_
  rw [wave_eq hPos,←u_pow_mod hPos]
  have hUp : b%q≤q := (Nat.mod_lt _ hPos).le
  exact (run_sound hq hQ hUp).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hUp) (by norm_num))
      (by positivity))

theorem radius_of_approx {K a q : ℕ} (hK : 4≤K) (hq : 3≤q) (hQ : q≤2000)
    (c : ℂ) {R : ℝ} (hR : ‖shiftApprox K q a-c‖+8*(q:ℝ)/scale≤R) :
    ‖shiftSpectrum K ((a:ℝ)/q)-c‖≤R := by
  have he := shiftApprox_sound (a:=a) hK hq hQ
  have ht := norm_add_le (shiftSpectrum K ((a:ℝ)/q)-shiftApprox K q a) (shiftApprox K q a-c)
  rw [sub_add_sub_cancel, norm_sub_rev _ (shiftApprox K q a)] at ht
  linarith only [ht,he,hR]

#print axioms shiftApprox_sound
#print axioms radius_of_approx
end GBLinnikAngularShiftCert
