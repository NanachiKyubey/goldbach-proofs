import GBLinnikMajorAnalyticCompactRiemann
import Mathlib.Algebra.Ring.GeomSum

open Finset Complex
open scoped ComplexConjugate
namespace GBLinnikMajorAnalyticCompactBetaFormula
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)
open GBLinnikFourier
noncomputable section

def e (t : ℝ) : ℂ := wave 1 t
lemma e_add (x y : ℝ) : e (x+y)=e x*e y := wave_add_arg 1 x y
lemma e_zero : e 0=1 := by simp [e,wave]
lemma e_ne_zero (x : ℝ) : e x≠0 := Complex.exp_ne_zero _
lemma e_nat (n : ℕ) (x : ℝ) : e x^n=wave (n:ℤ) x := by
  unfold e wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma e_n_mul (n : ℕ) (x : ℝ) : e ((n:ℝ)*x)=e x^n := by
  rw [e_nat]
  unfold e wave
  push_cast
  congr 1
  ring

lemma e_one : e 1=1 := by
  unfold e wave
  simp only [Int.cast_one,Complex.ofReal_one,mul_one]
  exact Complex.exp_two_pi_mul_I

lemma e_neg (x : ℝ) : e (-x)=(e x)⁻¹ := by
  have h : e x*e (-x) = 1 := by rw [← e_add,add_neg_cancel,e_zero]
  calc
    _ = (e x)⁻¹*(e x*e (-x)) := by rw [← mul_assoc,inv_mul_cancel₀ (e_ne_zero _),one_mul]
    _ = _ := by rw [h,mul_one]

lemma sine_in_e (t : ℝ) :
    ((Real.sin (Real.pi*t)^2:ℝ):ℂ) = (2-e t-e (-t))/4 := by
  have htw : ((2:ℂ)*↑Real.pi*Complex.I*(1:ℂ)*(t:ℂ)) =
      ((2*Real.pi*t:ℝ):ℂ)*Complex.I := by push_cast; ring
  have htw' : ((2:ℂ)*↑Real.pi*Complex.I*(1:ℂ)*((-t:ℝ):ℂ)) =
      ((-(2*Real.pi*t):ℝ):ℂ)*Complex.I := by push_cast; ring
  unfold e wave
  rw [Int.cast_one,htw,htw',Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have he : Complex.cos (↑(2*Real.pi*t:ℝ)) = (Real.cos (2*(Real.pi*t)):ℂ) := by
    rw [show (2:ℝ)*Real.pi*t=2*(Real.pi*t) by ring,Complex.ofReal_cos]
  have hbase : (Real.sin (Real.pi*t))^2=(1-Real.cos (2*(Real.pi*t)))/2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t)]
  rw [he,hbase,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring


def discZero (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ range N, ((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*wave (n:ℤ) β

lemma disc_zero_eq (N : ℕ) (hN : 0<N) (β : ℝ) :
    discreteMain N β=discZero N β := by
  let f (n : ℕ) : ℂ := ((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*wave (n:ℤ) β
  have hZ : f 0=0 := by simp [f]
  have hT : f N=0 := by
    have hNp : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have he : Real.pi*(N:ℝ)/N=Real.pi := by field_simp
    unfold f
    rw [he,Real.sin_pi]
    simp
  have h₁ := sum_range_succ f N
  have h₂ := sum_range_succ' f N
  rw [hT,add_zero] at h₁
  rw [hZ,add_zero] at h₂
  exact h₂.symm.trans h₁

lemma disc_geom (N : ℕ) (hN : 0<N) (β : ℝ) :
    discreteMain N β =
      (∑ n ∈ range N, e β^n)/2 -
      (∑ n ∈ range N, e (β+1/N)^n)/4 -
      (∑ n ∈ range N, e (β-1/N)^n)/4 := by
  rw [disc_zero_eq N hN]
  unfold discZero
  simp_rw [Finset.sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have hSin : ((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ) =
      (2-e (1/N)^n-e (-(1/N))^n)/4 := by
    have hR : Real.pi*(n:ℝ)/N=Real.pi*((n:ℝ)/N) := by ring
    rw [hR,sine_in_e,←e_n_mul,←e_n_mul]
    congr 3 <;> ring
  have hp : e (β+1/(N:ℝ))=e β*e (1/(N:ℝ)) := e_add _ _
  have hm : e (β-1/(N:ℝ))=e β*e (-(1/(N:ℝ))) := by rw [sub_eq_add_neg,e_add]
  rw [hSin,← e_nat (n:=n) (x:=β),hp,hm,mul_pow,mul_pow]
  ring

private lemma three_frac (z w v P : ℂ)
    (hz : z≠1) (hw : z*w≠1) (hv : z*v≠1) (hW : w*v=1) :
    (P-1)/(z-1)/2-(P-1)/(z*w-1)/4-(P-1)/(z*v-1)/4 =
      (1-P)*z*(1+z)*((2-w-v)/4)/((1-z)*(1-z*w)*(1-z*v)) := by
  have hN :
      2*(1-z*w)*(1-z*v)-(1-z)*(1-z*v)-(1-z)*(1-z*w)=z*(1+z)*(2-w-v) := by
    linear_combination 2*z^2*hW
  have hz' := sub_ne_zero.mpr hz
  have hw' := sub_ne_zero.mpr hw
  have hv' := sub_ne_zero.mpr hv
  have hz'' := sub_ne_zero.mpr (Ne.symm hz)
  have hw'' := sub_ne_zero.mpr (Ne.symm hw)
  have hv'' := sub_ne_zero.mpr (Ne.symm hv)
  calc
    _ = (1-P)*(2*(1-z*w)*(1-z*v)-(1-z)*(1-z*v)-(1-z)*(1-z*w))/
        (4*((1-z)*(1-z*w)*(1-z*v))) := by
      field_simp [hz',hw',hv',hz'',hw'',hv'']
      <;> ring
    _ = _ := by
      rw [hN]
      field_simp [hz'',hw'',hv'']
      <;> ring

/-- The exact three-pole rational factor giving the |β|^{-3} amplitude
decay away from zero and the two 1/N offsets. -/
theorem disc_fraction (N : ℕ) (hN : 0<N) (β : ℝ)
    (hz : e β≠1) (hp : e (β+1/N)≠1) (hm : e (β-1/N)≠1) :
    discreteMain N β =
      (1-e β^N)*e β*(1+e β)*((Real.sin (Real.pi/N)^2:ℝ):ℂ)/
        ((1-e β)*(1-e (β+1/N))*(1-e (β-1/N))) := by
  have hnR : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have heP : e (1/(N:ℝ))^N=1 := by
    rw [← e_n_mul,show (N:ℝ)*(1/N)=1 by field_simp,e_one]
  have heM : e (-(1/(N:ℝ)))^N=1 := by rw [e_neg,inv_pow,heP,inv_one]
  have hP : e (β+1/N)^N=e β^N := by rw [e_add,mul_pow,heP,mul_one]
  have hM : e (β-1/N)^N=e β^N := by rw [sub_eq_add_neg,e_add,mul_pow,heM,mul_one]
  have hSin : ((Real.sin (Real.pi/N)^2:ℝ):ℂ) =
      (2-e (1/N)-e (-(1/N)))/4 := by rw [show Real.pi/(N:ℝ)=Real.pi*(1/N) by ring,sine_in_e]
  rw [disc_geom N hN,geom_sum_eq hz,geom_sum_eq hp,geom_sum_eq hm,hP,hM,hSin]
  have hW : e (1/(N:ℝ))*e (-(1/(N:ℝ)))=1 := by rw [← e_add,add_neg_cancel,e_zero]
  have hEp : e (β+1/(N:ℝ))=e β*e (1/(N:ℝ)) := e_add _ _
  have hEm : e (β-1/(N:ℝ))=e β*e (-(1/(N:ℝ))) := by rw [sub_eq_add_neg,e_add]
  rw [hEp,hEm]
  rw [hEp] at hp
  rw [hEm] at hm
  exact three_frac _ _ _ _ hz hp hm hW

lemma e_norm (t : ℝ) : ‖e t‖=1 := by
  unfold e wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma e_chord (t : ℝ) : ‖1-e t‖ = 2*|Real.sin (Real.pi*t)| := by
  rw [norm_sub_rev]
  unfold e wave
  have he : ((2:ℂ)*↑Real.pi*Complex.I*↑(1:ℤ)*(t:ℂ)) =
      Complex.I*((2*Real.pi*t:ℝ):ℂ) := by push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hr : (2*Real.pi*t)/2=Real.pi*t := by ring
  simp [hr]

theorem disc_fraction_amplitude (N : ℕ) (hN : 0<N) (β : ℝ)
    (hz : e β≠1) (hp : e (β+1/N)≠1) (hm : e (β-1/N)≠1) :
    ‖discreteMain N β‖ ≤
      Real.sin (Real.pi/N)^2 /
        (2*(|Real.sin (Real.pi*β)| * |Real.sin (Real.pi*(β+1/N))| * |Real.sin (Real.pi*(β-1/N))|)) := by
  rw [disc_fraction N hN β hz hp hm,norm_div]
  simp only [norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg (Real.sin (Real.pi/N)))]
  have hA : ‖1-e β^N‖≤2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_one,norm_pow,e_norm,one_pow]
    norm_num
  have hB : ‖1+e β‖≤2 := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one,e_norm]
    norm_num
  have hC := mul_le_mul hA hB (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  simp_rw [e_chord]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) (by positivity)).trans_eq
  have hS (x : ℝ) (hx : e x≠1) : |Real.sin (Real.pi*x)|≠0 := by
    have h := (norm_ne_zero_iff).2 (sub_ne_zero.mpr (Ne.symm hx))
    rw [e_chord] at h
    exact fun hh => h (by simp [hh])
  field_simp [hS _ hz,hS _ hp,hS _ hm]
  <;> ring


end
end GBLinnikMajorAnalyticCompactBetaFormula
#print axioms GBLinnikMajorAnalyticCompactBetaFormula.disc_fraction

#print axioms GBLinnikMajorAnalyticCompactBetaFormula.disc_fraction_amplitude
