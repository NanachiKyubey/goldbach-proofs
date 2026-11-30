import GBLinnikTransferDP
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
namespace GBLinnikTransfer

theorem projection_upper {p q x y e u v : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hxy : |x-y| ≤ e)
    (hu : Real.cos y ≤ u) (hv : Real.sin y ≤ v) :
    p * Real.cos x + q * Real.sin x ≤ p*u + q*v + (p+q)*e := by
  have hc := (le_abs_self (Real.cos x-Real.cos y)).trans
    ((Real.abs_cos_sub_cos_le x y).trans hxy)
  have hs := (le_abs_self (Real.sin x-Real.sin y)).trans
    ((Real.abs_sin_sub_sin_le x y).trans hxy)
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (show Real.cos x ≤ u+e by linarith) hp)
    (mul_le_mul_of_nonneg_left (show Real.sin x ≤ v+e by linarith) hq)).trans_eq (by ring)

theorem exp_taylor_upper {x : ℝ} {n : ℕ} (hx : |x| ≤ 1) (hn : 0 < n) :
    Real.exp x ≤ (∑ m ∈ range n, x^m / m.factorial) +
      ((n+1 : ℝ) / ((n.factorial : ℝ)*n)) := by
  have h := (le_abs_self _).trans (Real.exp_bound hx hn)
  have h' : |x|^n ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have h'' := mul_le_mul_of_nonneg_right h' (show
    (0 : ℝ) ≤ (n+1 : ℝ) / ((n.factorial : ℝ)*n) by positivity)
  rw [one_mul] at h''
  exact sub_le_iff_le_add'.mp ((by simpa only [Nat.cast_succ] using h : _ ≤ _).trans h'')

theorem concrete_axis_weight (x : ℝ) :
    Real.exp ((4/5:ℝ)*Real.cos x) / 2 ≤ (1166826:ℝ) / 2^20 := by
  have hx : (4/5:ℝ) * Real.cos x ≤ 4/5 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one x) (by norm_num : (0:ℝ) ≤ 4/5)
  have h := exp_taylor_upper (x := (4/5:ℝ)) (n := 11) (by norm_num) (by norm_num)
  refine (div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr hx).trans h) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms projection_upper
#print axioms concrete_axis_weight

theorem projection_upper_signed {p q x y e u v a b : ℝ}
    (hxy : |x-y| ≤ e)
    (hu : |Real.cos y - u| ≤ a) (hv : |Real.sin y - v| ≤ b) :
    p * Real.cos x + q * Real.sin x ≤ p*u + q*v + |p| *(e+a)+|q| *(e+b) := by
  have hcos : |Real.cos x-u| ≤ e+a :=
    (abs_sub_le (Real.cos x) (Real.cos y) u).trans
      (add_le_add ((Real.abs_cos_sub_cos_le x y).trans hxy) hu)
  have hsin : |Real.sin x-v| ≤ e+b :=
    (abs_sub_le (Real.sin x) (Real.sin y) v).trans
      (add_le_add ((Real.abs_sin_sub_sin_le x y).trans hxy) hv)
  have hC : p*(Real.cos x-u) ≤ |p| *(e+a) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
  have hS : q*(Real.sin x-v) ≤ |q| *(e+b) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
  nlinarith only [hC,hS]

theorem phase_for_rational_pi {x m P e ε cap : ℝ}
    (hxm : |x-m| ≤ e) (hP : |Real.pi-P| ≤ ε) (hcap : Real.pi ≤ cap) :
    |2*Real.pi*x-2*P*m| ≤ 2*cap*e + 2*ε*|m| := by
  have h₁ : |2*Real.pi*(x-m)| ≤ 2*cap*e := by
    rw [abs_mul, abs_of_pos (show 0<2*Real.pi by positivity)]
    exact mul_le_mul (by linarith) hxm (abs_nonneg _) (by linarith [Real.pi_pos])
  have h₂ : |2*(Real.pi-P)*m| ≤ 2*ε*|m| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have he : 2*Real.pi*x-2*P*m = 2*Real.pi*(x-m)+2*(Real.pi-P)*m := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

#print axioms projection_upper_signed
#print axioms phase_for_rational_pi

noncomputable def cexpTaylor (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range n, z^k/k.factorial

theorem cos_sin_taylor {n : ℕ} {x A : ℝ} (hA : |x| ≤ A)
    (hAn : A / (n.succ : ℝ) ≤ 1/2) :
    |Real.cos x - (cexpTaylor n ((x:ℂ)*Complex.I)).re| ≤ A^n / n.factorial * 2 ∧
    |Real.sin x - (cexpTaylor n ((x:ℂ)*Complex.I)).im| ≤ A^n / n.factorial * 2 := by
  let z : ℂ := (x:ℂ)*Complex.I
  have hz : ‖z‖ = |x| := by simp [z]
  have hd := Complex.exp_bound' (x := z) (n := n) (by
    rw [hz]; exact (div_le_div_of_nonneg_right hA (by positivity)).trans hAn)
  have htail : ‖Complex.exp z - cexpTaylor n z‖ ≤ A^n / n.factorial * 2 := by
    refine hd.trans ?_
    rw [hz]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA n) (by positivity)) (by norm_num)
  constructor
  · have h := (Complex.abs_re_le_norm (Complex.exp z - cexpTaylor n z)).trans htail
    simpa only [z, Complex.sub_re, Complex.exp_ofReal_mul_I_re] using h
  · have h := (Complex.abs_im_le_norm (Complex.exp z - cexpTaylor n z)).trans htail
    simpa only [z, Complex.sub_im, Complex.exp_ofReal_mul_I_im] using h

theorem exp_taylor_general {n : ℕ} {x A : ℝ} (hA : |x| ≤ A)
    (hAn : A / (n.succ : ℝ) ≤ 1/2) :
    Real.exp x ≤ (∑ k ∈ range n, x^k/k.factorial) + A^n / n.factorial * 2 := by
  have hz : ‖(x:ℂ)‖ = |x| := Complex.norm_real _
  have hd := Complex.exp_bound' (x := (x:ℂ)) (n := n) (by
    rw [hz]; exact (div_le_div_of_nonneg_right hA (by positivity)).trans hAn)
  have htail : ‖Complex.exp (x:ℂ) - cexpTaylor n (x:ℂ)‖ ≤ A^n / n.factorial * 2 := by
    refine hd.trans ?_
    rw [hz]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA n) (by positivity)) (by norm_num)
  have hre : (cexpTaylor n (x:ℂ)).re = ∑ k ∈ range n, x ^ k / k.factorial := by
    have hcast : cexpTaylor n (x:ℂ) = (((∑ k ∈ range n, x ^ k / k.factorial) : ℝ) : ℂ) := by
      unfold cexpTaylor
      push_cast
      rfl
    rw [hcast,Complex.ofReal_re]
  have h := (Complex.abs_re_le_norm _).trans htail
  rw [Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re, hre] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

#print axioms cos_sin_taylor
#print axioms exp_taylor_general
end GBLinnikTransfer
