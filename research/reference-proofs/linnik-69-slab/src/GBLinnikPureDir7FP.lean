import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Rat.Floor

namespace GBLinnikPureDir7.FP
def next (B j : ℕ) (bit : Bool) : ℕ :=
  (2*j + if bit then 1 else 0) % (2^B)

def ceilDiv (n d : ℕ) := (n + (d - 1)) / d

theorem le_mul_ceilDiv (n d : ℕ) (hd : 0 < d) : n ≤ d * ceilDiv n d := by
  unfold ceilDiv
  have hh := Nat.mod_add_div (n + (d - 1)) d
  have hm := Nat.mod_lt (n + (d - 1)) hd
  omega

theorem div_le_ceilDiv (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ ceilDiv n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  rw [mul_comm]
  exact_mod_cast le_mul_ceilDiv n d hd

def axisP : ℚ := 314159265358979323846 / 10^20
def axisE : ℚ := 1 / 10^20
end GBLinnikPureDir7.FP


open Finset
namespace GBLinnikPureDir7.FP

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

end GBLinnikPureDir7.FP


namespace GBLinnikPureDir7.FP
open Finset

private theorem cos_cell_left {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1/2) :
    Real.cos (2*Real.pi*x) ≤ Real.cos (2*Real.pi*y) := by
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_
    (mul_le_mul_of_nonneg_left hxy (by positivity))
  have he := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity)
  linarith

theorem axis_cell_endpoint {H j : ℕ} (hj : j < 2*H) {x : ℝ}
    (hx : (j:ℝ)/(2*(H:ℝ)) ≤ x) (hx' : x ≤ ((j:ℝ)+1)/(2*(H:ℝ))) :
    Real.cos (2*Real.pi*x) ≤ Real.cos
      (2*Real.pi*((min j (2*H-j-1):ℕ):ℝ)/(2*(H:ℝ))) := by
  have hH : 0 < H := by omega
  have hHp : (0:ℝ) < H := by exact_mod_cast hH
  have hHp2 : (0:ℝ) < 2*(H:ℝ) := by positivity
  by_cases h : j < H
  · rw [min_eq_left (by omega)]
    have hJ : (j:ℝ)+1 ≤ H := by exact_mod_cast h
    have hh : x ≤ 1/2 := hx'.trans ((div_le_iff₀ hHp2).mpr (by linarith))
    convert cos_cell_left (by positivity) hx hh using 2; ring
  · rw [min_eq_right (by omega)]
    have hJ : (H:ℝ) ≤ j := by exact_mod_cast (show H ≤ j by omega)
    have he : Real.cos (2*Real.pi*(1-x)) = Real.cos (2*Real.pi*x) := by
      rw [show 2*Real.pi*(1-x) = 2*Real.pi-2*Real.pi*x by ring, Real.cos_two_pi_sub]
    rw [← he]
    have hx₁ : 1-x ≤ 1/2 := by
      have h₂ := (le_div_iff₀ hHp2).mpr (show (1/2:ℝ)*(2*H) ≤ j by linarith)
      linarith [h₂.trans hx]
    have he' : ((2*H-j-1:ℕ):ℝ) = 2*(H:ℝ)-(j:ℝ)-1 := by
      push_cast [Nat.cast_sub (show j ≤ 2*H by omega), Nat.cast_sub (show 1 ≤ 2*H-j by omega)]
      rfl
    have hx₂ : ((2*H-j-1:ℕ):ℝ)/(2*(H:ℝ)) ≤ 1-x := by
      rw [he',sub_sub,sub_div,(div_self hHp2.ne')]
      exact sub_le_sub_left hx' _
    convert cos_cell_left (by positivity) hx₂ hx₁ using 2; ring

private theorem cexpTaylor_succ (n : ℕ) (z : ℂ) :
    cexpTaylor (n+1) z = cexpTaylor n z + z^n/n.factorial := by
  unfold cexpTaylor
  rw [Finset.sum_range_succ]

private theorem pow_I_even (x : ℝ) (n : ℕ) :
    ((x:ℂ)*Complex.I)^(2*n) = (((-1:ℝ)^n*x^(2*n):ℝ):ℂ) := by
  rw [mul_pow, pow_mul Complex.I 2 n, Complex.I_sq]
  push_cast
  ring

theorem cexpTaylor_re_even (n : ℕ) (x : ℝ) :
    (cexpTaylor (2*n) ((x:ℂ)*Complex.I)).re =
      ∑ k ∈ range n, (-1:ℝ)^k * x^(2*k)/(2*k).factorial := by
  induction n with
  | zero => simp [cexpTaylor]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, cexpTaylor_succ, cexpTaylor_succ, Finset.sum_range_succ]
    simp only [Complex.add_re, ih, pow_succ (((x:ℂ)*Complex.I)) (2*n), pow_I_even]
    have h₁ : (((((-1:ℝ)^n*x^(2*n):ℝ):ℂ))/(Nat.factorial (2*n):ℂ)).re =
        (-1:ℝ)^n*x^(2*n)/(Nat.factorial (2*n):ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have h₂ :
        (((((-1:ℝ)^n*x^(2*n):ℝ):ℂ) * ((x:ℂ)*Complex.I)) / (Nat.factorial (2*n+1):ℂ)).re = 0 := by
      rw [← mul_assoc, show ((((-1:ℝ)^n*x^(2*n):ℝ):ℂ)*(x:ℂ)) =
          (((-1:ℝ)^n*x^(2*n)*x:ℝ):ℂ) by push_cast; rfl,
        mul_comm _ Complex.I, mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    rw [h₁,h₂,add_zero]

theorem cos_rat_poly_enclosure {n : ℕ} {x A : ℝ} (hA : |x| ≤ A)
    (hAn : A / ((2*n).succ : ℝ) ≤ 1/2) :
    |Real.cos x - ∑ k ∈ range n, (-1:ℝ)^k*x^(2*k)/(2*k).factorial| ≤
      2*A^(2*n)/(2*n).factorial := by
  have h := (cos_sin_taylor (n := 2*n) hA hAn).1
  rw [cexpTaylor_re_even] at h
  exact h.trans_eq (by ring)

end GBLinnikPureDir7.FP


namespace GBLinnikPureDir7.FP

noncomputable def dirProj (p q x : ℝ) := p*Real.cos x + q*Real.sin x

theorem dirProj_abs {p q : ℝ} (h : p^2+q^2=1) (x : ℝ) :
    |dirProj p q x| ≤ 1 := by
  rw [abs_le]
  have he : (dirProj p q x)^2+(p*Real.sin x-q*Real.cos x)^2 = 1 := by
    unfold dirProj
    calc
      _ = (p^2+q^2)*(Real.sin x^2+Real.cos x^2) := by ring
      _ = 1 := by rw [h,Real.sin_sq_add_cos_sq,one_mul]
  constructor
  · by_contra! hh
    nlinarith only [he,sq_nonneg (p*Real.sin x-q*Real.cos x),
      mul_pos (sub_pos.mpr hh) (show 0 < 1-dirProj p q x by linarith)]
  · by_contra! hh
    nlinarith only [he,sq_nonneg (p*Real.sin x-q*Real.cos x),
      mul_pos (sub_pos.mpr hh) (show 0 < dirProj p q x+1 by linarith)]

private theorem dirProj_convex {p q : ℝ} (hpq : p^2+q^2=1) :
    ConvexOn ℝ Set.univ (fun x => dirProj p q x+x^2/2) := by
  let F : ℝ → ℝ := fun x => dirProj p q x+x^2/2
  let G : ℝ → ℝ := fun x => p*(-Real.sin x)+q*Real.cos x+x
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have h := (((Real.hasDerivAt_cos x).const_mul p).add
      ((Real.hasDerivAt_sin x).const_mul q)).add (((hasDerivAt_pow 2 x)).div_const 2)
    convert h using 1
    all_goals first | rfl | (simp [G])
  have hG (x : ℝ) : HasDerivAt G (1-dirProj p q x) x := by
    have h := ((((Real.hasDerivAt_sin x).neg).const_mul p).add
      ((Real.hasDerivAt_cos x).const_mul q)).add (hasDerivAt_id x)
    convert h using 1
    all_goals first | rfl | (simp [dirProj]; ring)
  have hderiv : deriv F = G := funext (fun x => (hF x).deriv)
  refine convexOn_of_deriv2_nonneg' convex_univ (fun x _ => (hF x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [hderiv]
    exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv F) x
    rw [hderiv,(hG x).deriv]
    exact sub_nonneg.mpr ((abs_le.mp (dirProj_abs hpq x)).2)

theorem dirProj_endpoint_cap {p q : ℝ} (hpq : p^2+q^2=1)
    {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    dirProj p q x ≤ max (dirProj p q a) (dirProj p q b) + (b-a)^2/8 := by
  by_cases he : a=b
  · have hx := le_antisymm (hb.trans he.ge) ha
    simp [hx,he]
  have hab : a<b := (ha.trans hb).lt_of_ne he
  let t : ℝ := (x-a)/(b-a)
  have hden : 0 < b-a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hb a)
  have hxt : (1-t)*a+t*b = x := by
    have h := (div_mul_cancel₀ (x-a) hden.ne' : t*(b-a)=x-a)
    nlinarith only [h]
  have h := (dirProj_convex hpq).2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
  simp only [smul_eq_mul,hxt] at h
  have hw : (1-t)*a^2/2+t*b^2/2 = x^2/2+(t*(1-t))*(b-a)^2/2 := by
    rw [← hxt]
    ring
  have hmax : (1-t)*dirProj p q a+t*dirProj p q b ≤ max (dirProj p q a) (dirProj p q b) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (dirProj p q a) (dirProj p q b)) (sub_nonneg.mpr ht1)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (dirProj p q a) (dirProj p q b)) ht0
    nlinarith only [h₁,h₂]
  have hq : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hs := mul_le_mul_of_nonneg_right hq (show 0 ≤ (b-a)^2/2 by positivity)
  nlinarith only [h,hw,hmax,hs]

end GBLinnikPureDir7.FP


namespace GBLinnikPureDir7.FP
open Finset

def fixedTaylorTerm (S X : ℕ) : ℕ → ℕ×ℕ
  | 0 => (S,S)
  | n+1 =>
    let p := fixedTaylorTerm S X n
    (p.1*X/(S*(n+1)), ceilDiv (p.2*X) (S*(n+1)))

private theorem floorDiv_real_le (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
  exact_mod_cast Nat.div_mul_le_self n d

theorem fixedTaylorTerm_sound (S X : ℕ) (hS : 0<S) (n : ℕ) :
    ((fixedTaylorTerm S X n).1:ℝ)/S ≤ ((X:ℝ)/S)^n/(n.factorial:ℝ) ∧
      ((X:ℝ)/S)^n/(n.factorial:ℝ) ≤ ((fixedTaylorTerm S X n).2:ℝ)/S := by
  have hSr : (0:ℝ)<S := by exact_mod_cast hS
  have hx : (0:ℝ) ≤ (X:ℝ)/S := by positivity
  induction n with
  | zero =>
    simp [fixedTaylorTerm,hSr.ne']
  | succ n ih =>
    have hden : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hdn : 0 < S*(n+1) := by positivity
    have he :
        ((X:ℝ)/S)^(n+1)/((n+1).factorial:ℝ) =
        ((((X:ℝ)/S)^n/(n.factorial:ℝ))*((X:ℝ)/S))/((n:ℝ)+1) := by
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hp : (0:ℝ)<n.factorial := by positivity
      field_simp
    constructor
    · rw [he]
      change (((((fixedTaylorTerm S X n).1*X)/(S*(n+1))):ℕ):ℝ)/S ≤ _
      refine (div_le_div_of_nonneg_right (floorDiv_real_le _ _ hdn) hSr.le).trans ?_
      push_cast
      have hp :
          (↑(fixedTaylorTerm S X n).1 * (X:ℝ) / ((S:ℝ)*((n:ℝ)+1))) / S =
          ((↑(fixedTaylorTerm S X n).1 / S)*((X:ℝ)/S))/((n:ℝ)+1) := by field_simp [hSr.ne', hden.ne']
      rw [hp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih.1 hx) hden.le
    · rw [he]
      change _ ≤ (ceilDiv ((fixedTaylorTerm S X n).2*X) (S*(n+1)):ℝ)/S
      apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih.2 hx) hden.le)
      have hp :
          ((↑(fixedTaylorTerm S X n).2 / S)*((X:ℝ)/S))/((n:ℝ)+1) =
          (↑(fixedTaylorTerm S X n).2 * (X:ℝ) / ((S:ℝ)*((n:ℝ)+1))) / S := by field_simp [hSr.ne', hden.ne']
      rw [hp]
      have hb := div_le_ceilDiv ((fixedTaylorTerm S X n).2*X) (S*(n+1)) hdn
      push_cast at hb
      exact div_le_div_of_nonneg_right hb hSr.le

def fixedSignedTerm (S X k : ℕ) (pos : Bool) : ℤ :=
  if pos then (fixedTaylorTerm S X k).2 else -((fixedTaylorTerm S X k).1:ℤ)

theorem fixedSignedTerm_sound (S X k : ℕ) (hS : 0<S) (pos : Bool) :
    (if pos then (1:ℝ) else -1)*((X:ℝ)/S)^k/(k.factorial:ℝ) ≤
      (fixedSignedTerm S X k pos:ℝ)/S := by
  have h := fixedTaylorTerm_sound S X hS k
  cases pos
  · simpa [fixedSignedTerm,neg_div] using neg_le_neg h.1
  · simpa [fixedSignedTerm] using h.2

def fixedSignedUpper (S X n : ℕ) (degree : ℕ → ℕ) (pos : ℕ → Bool) : ℤ :=
  ∑ k ∈ range n, fixedSignedTerm S X (degree k) (pos k)

theorem fixedSignedUpper_sound (S X n : ℕ) (hS : 0<S)
    (degree : ℕ → ℕ) (pos : ℕ → Bool) :
    (∑ k ∈ range n, (if pos k then (1:ℝ) else -1)*((X:ℝ)/S)^(degree k)/((degree k).factorial:ℝ)) ≤
      (fixedSignedUpper S X n degree pos :ℝ)/S := by
  unfold fixedSignedUpper
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun k _ => fixedSignedTerm_sound S X (degree k) hS (pos k)

theorem fixedSignedUpper_cos (S X n : ℕ) (hS : 0<S) :
    (∑ k ∈ range n, (-1:ℝ)^k * ((X:ℝ)/S)^(2*k)/((2*k).factorial:ℝ)) ≤
      (fixedSignedUpper S X n (fun k => 2*k) (fun k => decide (Even k)) :ℝ)/S := by
  simpa [neg_one_pow_eq_ite] using
    fixedSignedUpper_sound S X n hS (fun k => 2*k) (fun k => decide (Even k))

theorem fixedSignedUpper_sin (S X n : ℕ) (hS : 0<S) :
    (∑ k ∈ range n, (-1:ℝ)^k * ((X:ℝ)/S)^(2*k+1)/((2*k+1).factorial:ℝ)) ≤
      (fixedSignedUpper S X n (fun k => 2*k+1) (fun k => decide (Even k)) :ℝ)/S := by
  simpa [neg_one_pow_eq_ite] using
    fixedSignedUpper_sound S X n hS (fun k => 2*k+1) (fun k => decide (Even k))

private def fixedAdvance (S X k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*X/(S*(k+1)), ceilDiv (p.2*X) (S*(k+1)))

private def fixedChoose (p : ℕ × ℕ) (b : Bool) : ℤ :=
  if b then (p.2:ℤ) else -((p.1:ℤ))

structure FixedTrigSum where
  current : ℕ × ℕ
  cosHi : ℤ
  sinHi : ℤ

def fixedTrigSum (S X : ℕ) (reverse : Bool) : ℕ → FixedTrigSum
  | 0 => ⟨(S,S),0,0⟩
  | n+1 =>
    let v := fixedTrigSum S X reverse n
    let c := (decide (Even n)) != reverse
    let odd := fixedAdvance S X (2*n) v.current
    ⟨fixedAdvance S X (2*n+1) odd, v.cosHi+fixedChoose v.current c, v.sinHi+fixedChoose odd c⟩

theorem fixedTrigSum_cache (S X : ℕ) (reverse : Bool) (n : ℕ) :
    (fixedTrigSum S X reverse n).current = fixedTaylorTerm S X (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedTrigSum,show 2*(n+1)=2*n+1+1 by omega, fixedTaylorTerm,fixedTaylorTerm]
    dsimp only
    rw [ih]
    rfl

theorem fixedTrigSum_cos (S X : ℕ) (reverse : Bool) (n : ℕ) :
    (fixedTrigSum S X reverse n).cosHi =
      fixedSignedUpper S X n (fun k => 2*k) (fun k => (decide (Even k)) != reverse) := by
  induction n with
  | zero => simp [fixedTrigSum,fixedSignedUpper]
  | succ n ih =>
    rw [fixedTrigSum, fixedSignedUpper, Finset.sum_range_succ]
    dsimp only
    rw [ih, fixedTrigSum_cache]
    rfl

theorem fixedTrigSum_sin (S X : ℕ) (reverse : Bool) (n : ℕ) :
    (fixedTrigSum S X reverse n).sinHi =
      fixedSignedUpper S X n (fun k => 2*k+1) (fun k => (decide (Even k)) != reverse) := by
  induction n with
  | zero => simp [fixedTrigSum,fixedSignedUpper]
  | succ n ih =>
    rw [fixedTrigSum, fixedSignedUpper, Finset.sum_range_succ]
    dsimp only
    rw [ih, fixedTrigSum_cache]
    rfl

theorem fixedSignedLower_sound (S X n : ℕ) (hS : 0<S)
    (degree : ℕ → ℕ) (pos : ℕ → Bool) :
    -(fixedSignedUpper S X n degree (fun k => !(pos k)) :ℝ)/S ≤
      (∑ k ∈ range n, (if pos k then (1:ℝ) else -1)*((X:ℝ)/S)^(degree k)/((degree k).factorial:ℝ)) := by
  have h := neg_le_neg (fixedSignedUpper_sound S X n hS degree (fun k => !(pos k)))
  rw [← neg_div, ← Finset.sum_neg_distrib] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro k hk
  cases hp : pos k <;> simp [neg_div]

theorem fixedTrigLower_cos (S X n : ℕ) (hS : 0<S) :
    -(fixedTrigSum S X true n).cosHi / (S:ℝ) ≤
      ∑ k ∈ range n, (-1:ℝ)^k*((X:ℝ)/S)^(2*k)/((2*k).factorial:ℝ) := by
  rw [fixedTrigSum_cos]
  simpa [neg_one_pow_eq_ite] using
    fixedSignedLower_sound S X n hS (fun k => 2*k) (fun k => decide (Even k))

theorem fixedTrigLower_sin (S X n : ℕ) (hS : 0<S) :
    -(fixedTrigSum S X true n).sinHi / (S:ℝ) ≤
      ∑ k ∈ range n, (-1:ℝ)^k*((X:ℝ)/S)^(2*k+1)/((2*k+1).factorial:ℝ) := by
  rw [fixedTrigSum_sin]
  simpa [neg_one_pow_eq_ite] using
    fixedSignedLower_sound S X n hS (fun k => 2*k+1) (fun k => decide (Even k))

private def fixedExpSign (neg : Bool) (k : ℕ) : Bool := !neg || decide (Even k)

structure FixedExpSum where
  current : ℕ × ℕ
  upper : ℤ

def fixedExpSum (S X : ℕ) (neg : Bool) : ℕ → FixedExpSum
  | 0 => ⟨(S,S),0⟩
  | n+1 =>
    let v := fixedExpSum S X neg n
    ⟨fixedAdvance S X n v.current, v.upper + fixedChoose v.current (fixedExpSign neg n)⟩

theorem fixedExpSum_cache (S X : ℕ) (neg : Bool) (n : ℕ) :
    (fixedExpSum S X neg n).current = fixedTaylorTerm S X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedExpSum,fixedTaylorTerm]
    dsimp only
    rw [ih]
    rfl

theorem fixedExpSum_upper (S X : ℕ) (neg : Bool) (n : ℕ) :
    (fixedExpSum S X neg n).upper = fixedSignedUpper S X n id (fixedExpSign neg) := by
  induction n with
  | zero => simp [fixedExpSum,fixedSignedUpper]
  | succ n ih =>
    rw [fixedExpSum,fixedSignedUpper,Finset.sum_range_succ]
    dsimp only
    rw [ih,fixedExpSum_cache]
    rfl

theorem fixedExpSum_sound (S X : ℕ) (neg : Bool) (n : ℕ) (hS : 0<S) :
    (∑ k ∈ range n, ((if neg then -((X:ℝ)/S) else (X:ℝ)/S)^k)/(k.factorial:ℝ)) ≤
      ((fixedExpSum S X neg n).upper:ℝ)/S := by
  rw [fixedExpSum_upper]
  refine le_trans ?_ (fixedSignedUpper_sound S X n hS id (fixedExpSign neg))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  cases neg
  · simp [fixedExpSign]
  · simp only [↓reduceIte]
    rw [neg_pow, neg_one_pow_eq_ite]
    simp [fixedExpSign]

end GBLinnikPureDir7.FP
open Finset
namespace GBLinnikPureDir7.FP
open Set

private theorem dirHasDeriv (p q x : ℝ) : HasDerivAt (dirProj p q) (dirProj q (-p) x) x := by
  have h := ((Real.hasDerivAt_cos x).const_mul p).add ((Real.hasDerivAt_sin x).const_mul q)
  convert h using 1
  all_goals first | rfl | (unfold dirProj; ring)

theorem dirHarmonic (p q a b x : ℝ) :
    dirProj p q x * Real.sin (b-a) =
    dirProj p q a*Real.sin (b-x) + dirProj p q b*Real.sin (x-a) := by
  simp only [dirProj, Real.sin_sub]
  ring

theorem dirSignNonpos {p q a b x : ℝ} (hab : a < b) (hπ : b-a<Real.pi)
    (ha : a≤x) (hb:x≤b) (h₁ : dirProj p q a ≤ 0) (h₂ : dirProj p q b ≤ 0) :
    dirProj p q x ≤ 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hπ
  apply nonpos_of_mul_nonpos_left _ hs
  rw [dirHarmonic]
  exact add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg h₁ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (mul_nonpos_of_nonpos_of_nonneg h₂ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))

theorem dirSignNonneg {p q a b x : ℝ} (hab : a < b) (hπ : b-a<Real.pi)
    (ha : a≤x) (hb:x≤b) (h₁ : 0 ≤ dirProj p q a) (h₂ : 0 ≤ dirProj p q b) :
    0 ≤ dirProj p q x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hπ
  apply nonneg_of_mul_nonneg_left _ hs
  rw [dirHarmonic]
  exact add_nonneg
    (mul_nonneg h₁ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
    (mul_nonneg h₂ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))

private theorem dirDiff (p q : ℝ) : Differentiable ℝ (dirProj p q) :=
  fun x => (dirHasDeriv p q x).differentiableAt

theorem dirMaxRight {p q a b x : ℝ} (hab : a<b) (hπ : b-a<Real.pi)
    (ha : a≤x) (hb:x≤b) (h₁ : 0 ≤ dirProj q (-p) a) (h₂ : 0 ≤ dirProj q (-p) b) :
    dirProj p q x ≤ dirProj p q b := by
  have hd := dirDiff p q
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hd.continuous.continuousOn hd.differentiableOn
    (fun y hy => by
      rw [(dirHasDeriv p q y).deriv]
      have hy' := interior_subset hy
      exact dirSignNonneg hab hπ hy'.1 hy'.2 h₁ h₂)
  exact hm ⟨ha,hb⟩ ⟨hab.le,le_rfl⟩ hb

theorem dirMaxLeft {p q a b x : ℝ} (hab : a<b) (hπ : b-a<Real.pi)
    (ha : a≤x) (hb:x≤b) (h₁ : dirProj q (-p) a ≤ 0) (h₂ : dirProj q (-p) b ≤ 0) :
    dirProj p q x ≤ dirProj p q a := by
  have hd := dirDiff p q
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc a b) hd.continuous.continuousOn hd.differentiableOn
    (fun y hy => by
      rw [(dirHasDeriv p q y).deriv]
      have hy' := interior_subset hy
      exact dirSignNonpos hab hπ hy'.1 hy'.2 h₁ h₂)
  exact hm ⟨le_rfl,hab.le⟩ ⟨ha,hb⟩ ha

theorem dirMaxNearMin {p q a b x : ℝ} (hab : a<b) (hπ : b-a<Real.pi)
    (ha : a≤x) (hb:x≤b) (h₁ : dirProj p q a ≤ 0) (h₂ : dirProj p q b ≤ 0) :
    dirProj p q x ≤ max (dirProj p q a) (dirProj p q b) := by
  have hd : deriv (dirProj p q) = dirProj q (-p) := funext fun x => (dirHasDeriv p q x).deriv
  have hc : ConvexOn ℝ (Icc a b) (dirProj p q) := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc a b) (dirDiff p q).differentiableOn ?_ ?_
    · rw [hd]; exact (dirDiff q (-p)).differentiableOn
    · intro y hy
      change 0 ≤ deriv (deriv (dirProj p q)) y
      rw [hd, (dirHasDeriv q (-p) y).deriv]
      have h := dirSignNonpos hab hπ hy.1 hy.2 h₁ h₂
      unfold dirProj at h ⊢
      linarith only [h]
  let t : ℝ := (x-a)/(b-a)
  have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr ha) (by linarith)
  have ht1 : t≤1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have hxt : (1-t)*a+t*b=x := by
    have h := (div_mul_cancel₀ (x-a) (by linarith : b-a≠0) : t*(b-a)=x-a)
    nlinarith only [h]
  have hm := hc.2 (show a∈Icc a b from ⟨le_rfl,hab.le⟩)
    (show b∈Icc a b from ⟨hab.le,le_rfl⟩) (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
  simp only [smul_eq_mul,hxt] at hm
  refine hm.trans ?_
  have hL := mul_le_mul_of_nonneg_left (le_max_left (dirProj p q a) (dirProj p q b)) (sub_nonneg.mpr ht1)
  have hR := mul_le_mul_of_nonneg_left (le_max_right (dirProj p q a) (dirProj p q b)) ht0
  nlinarith only [hL,hR]

def directionCellCap (u₁ u₂ d₁lo d₁hi d₂lo d₂hi : ℚ) : ℚ :=
  min 1 <|
    if 0 ≤ d₁lo ∧ 0 ≤ d₂lo then u₂
    else if d₁hi ≤ 0 ∧ d₂hi ≤ 0 then u₁
    else if u₁ ≤ 0 ∧ u₂ ≤ 0 then max u₁ u₂
    else 1

theorem directionCellCap_sound {p q a b x : ℝ} (hpq : p^2+q^2=1)
    (hab : a<b) (hπ : b-a<Real.pi) (ha : a≤x) (hb : x≤b)
    (u₁ u₂ d₁lo d₁hi d₂lo d₂hi : ℚ)
    (hu₁ : dirProj p q a ≤ u₁) (hu₂ : dirProj p q b ≤ u₂)
    (hd₁lo : (d₁lo:ℝ) ≤ dirProj q (-p) a) (hd₁hi : dirProj q (-p) a ≤ d₁hi)
    (hd₂lo : (d₂lo:ℝ) ≤ dirProj q (-p) b) (hd₂hi : dirProj q (-p) b ≤ d₂hi) :
    dirProj p q x ≤ (directionCellCap u₁ u₂ d₁lo d₁hi d₂lo d₂hi:ℝ) := by
  have h1 := (abs_le.mp (dirProj_abs hpq x)).2
  unfold directionCellCap
  rw [Rat.cast_min, Rat.cast_one]
  apply le_min h1
  split_ifs with h h' h''
  · exact (dirMaxRight hab hπ ha hb ((by exact_mod_cast h.1 : (0:ℝ) ≤ d₁lo).trans hd₁lo)
      ((by exact_mod_cast h.2 : (0:ℝ) ≤ d₂lo).trans hd₂lo)).trans hu₂
  · exact (dirMaxLeft hab hπ ha hb (hd₁hi.trans (by exact_mod_cast h'.1))
      (hd₂hi.trans (by exact_mod_cast h'.2))).trans hu₁
  · rw [Rat.cast_max]
    exact (dirMaxNearMin hab hπ ha hb (hu₁.trans (by exact_mod_cast h''.1))
      (hu₂.trans (by exact_mod_cast h''.2))).trans (max_le_max hu₁ hu₂)
  · simpa using h1

private theorem cexpTaylor_succ₁ (n : ℕ) (z : ℂ) :
    cexpTaylor (n+1) z = cexpTaylor n z + z^n/n.factorial := by
  unfold cexpTaylor
  rw [Finset.sum_range_succ]

private theorem pow_I_even₁ (x : ℝ) (n : ℕ) :
    ((x:ℂ)*Complex.I)^(2*n) = (((-1:ℝ)^n*x^(2*n):ℝ):ℂ) := by
  rw [mul_pow, pow_mul Complex.I 2 n, Complex.I_sq]
  push_cast
  ring

theorem cexpTaylor_im_even (n : ℕ) (x : ℝ) :
    (cexpTaylor (2*n) ((x:ℂ)*Complex.I)).im =
      ∑ k ∈ range n, (-1:ℝ)^k * x^(2*k+1)/(2*k+1).factorial := by
  induction n with
  | zero => simp [cexpTaylor]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, cexpTaylor_succ₁, cexpTaylor_succ₁, Finset.sum_range_succ]
    simp only [Complex.add_im, ih, pow_succ (((x:ℂ)*Complex.I)) (2*n), pow_I_even₁]
    have h₁ : (((((-1:ℝ)^n*x^(2*n):ℝ):ℂ))/(Nat.factorial (2*n):ℂ)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    have h₂ :
        (((((-1:ℝ)^n*x^(2*n):ℝ):ℂ) * ((x:ℂ)*Complex.I)) / (Nat.factorial (2*n+1):ℂ)).im =
           (-1:ℝ)^n*x^(2*n+1)/(Nat.factorial (2*n+1):ℝ) := by
      rw [← mul_assoc, show ((((-1:ℝ)^n*x^(2*n):ℝ):ℂ)*(x:ℂ)) =
          (((-1:ℝ)^n*x^(2*n)*x:ℝ):ℂ) by push_cast; rfl,
        mul_comm _ Complex.I, mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
      simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
        Complex.ofReal_re,mul_zero,zero_add,one_mul]
      rw [pow_succ, mul_assoc]
    rw [h₁,h₂,add_zero]

theorem sin_rat_poly_enclosure {n : ℕ} {x A : ℝ} (hA : |x| ≤ A)
    (hAn : A / ((2*n).succ : ℝ) ≤ 1/2) :
    |Real.sin x - ∑ k ∈ range n, (-1:ℝ)^k*x^(2*k+1)/(2*k+1).factorial| ≤
      2*A^(2*n)/(2*n).factorial := by
  have h := (cos_sin_taylor (n := 2*n) hA hAn).2
  rw [cexpTaylor_im_even] at h
  exact h.trans_eq (by ring)

theorem transferExp_taylor_16 {x : ℝ} (hx : |x| ≤ 16) :
    Real.exp x ≤
      ((∑ m ∈ range 16, (x/16)^m/m.factorial) + (17:ℝ)/(Nat.factorial 16*16))^16 := by
  have hxn : |x/16| ≤ 1 := by
    rw [abs_div,abs_of_pos (show (0:ℝ)<16 by norm_num)]
    exact (div_le_one (by norm_num)).mpr hx
  have h := exp_taylor_upper (x:=x/16) (n:=16) hxn (by decide)
  norm_num only [Nat.cast_ofNat,show (16:ℝ)+1=17 by norm_num] at h
  have hh := pow_le_pow_left₀ (Real.exp_nonneg (x/16)) h 16
  rw [← Real.exp_nat_mul] at hh
  have ht : ((16:ℕ):ℝ)*(x/16)=x := by push_cast; ring
  rw [ht] at hh
  norm_num [Nat.factorial] at hh ⊢
  exact hh

def compactScale : ℕ := 2^60

def compactCapRound (u:ℚ) : ℚ :=
  max (-1) (min 1 (((⌈u*compactScale⌉ : ℤ):ℚ)/compactScale))

theorem compactCapRound_sound {z : ℝ} {u : ℚ} (hz : z ≤ u) (h1 : z ≤ 1) :
    z ≤ (compactCapRound u:ℝ) := by
  have hs : (0:ℚ) < compactScale := by norm_num [compactScale]
  have hr : u ≤ ((⌈u*compactScale⌉ : ℤ):ℚ)/compactScale := by
    exact (le_div_iff₀ hs).mpr (Int.le_ceil _)
  have hr' : z ≤ (((⌈u*compactScale⌉ : ℤ):ℚ)/compactScale:ℚ) := by
    exact hz.trans (by exact_mod_cast hr)
  unfold compactCapRound
  rw [Rat.cast_max, Rat.cast_min, Rat.cast_one]
  exact (le_min h1 hr').trans (le_max_right _ _)

theorem compactCapRound_abs (u : ℚ) : |(compactCapRound u:ℝ)| ≤ 1 := by
  rw [abs_le]
  unfold compactCapRound
  push_cast
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def compactExpPoly (z : ℚ) : ℚ :=
  (∑ m ∈ Finset.range 16, (z/16)^m/m.factorial) + (17:ℚ)/(Nat.factorial 16*16)

def compactWeightNat (t u : ℚ) : ℕ :=
  (⌈(compactExpPoly (t*compactCapRound u))^16 * compactScale/2⌉ : ℤ).toNat

theorem compactWeightNat_sound {z : ℝ} {t u : ℚ} (hq : z ≤ u) (h1 : z ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 16) :
    Real.exp ((t:ℝ)*z)/2 ≤ (compactWeightNat t u:ℝ)/compactScale := by
  let c := compactCapRound u
  let v : ℚ := t*c
  have ht := (show (0:ℝ) ≤ t by exact_mod_cast ht0)
  have ht' := (show (t:ℝ) ≤ 16 by exact_mod_cast ht1)
  have hv : |(v:ℝ)| ≤ 16 := by
    unfold v
    rw [Rat.cast_mul,abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul ht' (compactCapRound_abs u) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hUpper : Real.exp (v:ℝ) ≤ ((compactExpPoly v:ℝ)^16) := by
    unfold compactExpPoly
    push_cast
    exact transferExp_taylor_16 hv
  have hW0 : (0:ℚ) ≤ (compactExpPoly v)^16 := by positivity
  have hS0 : (0:ℚ) ≤ compactScale := by positivity
  let y : ℚ := (compactExpPoly v)^16*compactScale/2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hc : 0 ≤ (⌈y⌉:ℤ) := Int.ceil_nonneg hy
  have hcast := Int.toNat_of_nonneg hc
  have hr : y ≤ (compactWeightNat t u:ℚ) := by
    unfold compactWeightNat
    change y ≤ (((⌈y⌉:ℤ).toNat:ℕ):ℚ)
    rw [← Int.cast_natCast,hcast]
    exact Int.le_ceil _
  have hr' : (y:ℝ) ≤ compactWeightNat t u := by exact_mod_cast hr
  have hx : (t:ℝ)*z ≤ (v:ℝ) := by
    unfold v c
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left (compactCapRound_sound hq h1) ht
  have hExp := (Real.exp_le_exp.mpr hx).trans hUpper
  apply (le_div_iff₀ (by norm_num [compactScale])).mpr
  have hb := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hExp (show 0 ≤ (2:ℝ) by norm_num))
    (show (0:ℝ) ≤ compactScale by positivity)
  refine hb.trans ?_
  unfold y at hr'
  push_cast at hr'
  simpa only [div_mul_eq_mul_div] using hr'

def gridPhaseQ (N j : ℕ) : ℚ := 2*axisP*j/N

def gridCosQ (y:ℚ) : ℚ := ∑ k ∈ Finset.range 24, (-1:ℚ)^k*y^(2*k)/(2*k).factorial

def gridSinQ (y:ℚ) : ℚ := ∑ k ∈ Finset.range 24, (-1:ℚ)^k*y^(2*k+1)/(2*k+1).factorial

def gridPolyErr : ℚ := 2*(44/7:ℚ)^48/(Nat.factorial 48)
def gridErr : ℚ := gridPolyErr + 2*axisE

noncomputable def gridPhase (N j : ℕ) : ℝ := 2*Real.pi*j/N

private theorem gridPoly_enclosure {N j : ℕ} (hN : 0<N) (hj : j≤N) :
    |Real.cos (gridPhase N j) - (gridCosQ (gridPhaseQ N j):ℝ)| ≤ (gridErr:ℝ) ∧
    |Real.sin (gridPhase N j) - (gridSinQ (gridPhaseQ N j):ℝ)| ≤ (gridErr:ℝ) := by
  let y := (gridPhaseQ N j:ℝ)
  let a := gridPhase N j
  let e := (gridPolyErr:ℝ)
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hj' : (j:ℝ)≤N := by exact_mod_cast hj
  have hm : (j:ℝ)/N ≤ 1 := (div_le_one hN').mpr hj'
  have hmn : 0≤(j:ℝ)/N := by positivity
  have hp0 : (0:ℝ)≤axisP := by norm_num [axisP]
  have hπlo : (axisP:ℝ) ≤ Real.pi := by
    exact (show (axisP:ℝ) ≤ 3.14159265358979323846 by norm_num [axisP]).trans Real.pi_gt_d20.le
  have hπhi : Real.pi - (axisP:ℝ) ≤ (axisE:ℝ) := by
    have hp := Real.pi_lt_d20
    norm_num [axisP,axisE]
    linarith
  have hy : y= 2*(axisP:ℝ)*((j:ℝ)/N) := by
    unfold y gridPhaseQ
    push_cast
    ring
  have ha : a = 2*Real.pi*((j:ℝ)/N) := by unfold a gridPhase; ring
  have hya : |a-y| ≤ 2*(axisE:ℝ) := by
    rw [ha,hy,show 2*Real.pi*((j:ℝ)/N)-2*(axisP:ℝ)*((j:ℝ)/N) =
      2*(Real.pi-(axisP:ℝ))*((j:ℝ)/N) by ring]
    rw [abs_of_nonneg (by positivity :
      (0:ℝ)≤2*(Real.pi-(axisP:ℝ))*((j:ℝ)/N))]
    calc
      _ ≤ 2*(Real.pi-(axisP:ℝ))*1 :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := by linarith
  have hyb : |y| ≤ 44/7 := by
    rw [hy,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by norm_num [axisP])
  have hcos := cos_rat_poly_enclosure (n:=24) hyb (by norm_num)
  have hsin := sin_rat_poly_enclosure (n:=24) hyb (by norm_num)
  have hcos' : |Real.cos y-(gridCosQ (gridPhaseQ N j):ℝ)| ≤ e := by
    unfold gridCosQ e gridPolyErr
    push_cast
    exact hcos
  have hsin' : |Real.sin y-(gridSinQ (gridPhaseQ N j):ℝ)| ≤ e := by
    unfold gridSinQ e gridPolyErr
    push_cast
    exact hsin
  have hE : (gridErr:ℝ) = 2*(axisE:ℝ)+e := by
    unfold gridErr e
    push_cast
    ring
  rw [hE]
  exact ⟨(abs_sub_le _ (Real.cos y) _).trans (add_le_add ((Real.abs_cos_sub_cos_le a y).trans hya) hcos'),
    (abs_sub_le _ (Real.sin y) _).trans (add_le_add ((Real.abs_sin_sub_sin_le a y).trans hya) hsin')⟩

def gridProjQ (p q : ℚ) (N j : ℕ) :=
  p*gridCosQ (gridPhaseQ N j)+q*gridSinQ (gridPhaseQ N j)

def gridProjErr (p q:ℚ) : ℚ := (|p|+|q|)*gridErr

theorem gridProjection_enclosure (p q : ℚ) {N j : ℕ} (hN : 0<N) (hj : j≤N) :
    |dirProj (p:ℝ) (q:ℝ) (gridPhase N j)-(gridProjQ p q N j:ℝ)| ≤
      (gridProjErr p q:ℝ) := by
  have ⟨hc,hs⟩ := gridPoly_enclosure hN hj
  unfold dirProj gridProjQ gridProjErr
  push_cast
  have he : (p:ℝ)*Real.cos (gridPhase N j)+(q:ℝ)*Real.sin (gridPhase N j) -
      ((p:ℝ)*(gridCosQ (gridPhaseQ N j):ℝ)+(q:ℝ)*(gridSinQ (gridPhaseQ N j):ℝ)) =
      (p:ℝ)*(Real.cos (gridPhase N j)-(gridCosQ (gridPhaseQ N j):ℝ)) +
      (q:ℝ)*(Real.sin (gridPhase N j)-(gridSinQ (gridPhaseQ N j):ℝ)) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

def gridDirectionCap (p q:ℚ) (N j:ℕ) : ℚ :=
  directionCellCap
    (gridProjQ p q N j + gridProjErr p q)
    (gridProjQ p q N (j+1) + gridProjErr p q)
    (gridProjQ q (-p) N j - gridProjErr q (-p))
    (gridProjQ q (-p) N j + gridProjErr q (-p))
    (gridProjQ q (-p) N (j+1) - gridProjErr q (-p))
    (gridProjQ q (-p) N (j+1) + gridProjErr q (-p))

theorem gridDirectionCap_sound (p q:ℚ) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    {N j : ℕ} (hN : 2<N) (hj : j<N) {x : ℝ}
    (hl : gridPhase N j ≤ x) (hu : x ≤ gridPhase N (j+1)) :
    dirProj (p:ℝ) (q:ℝ) x ≤ (gridDirectionCap p q N j:ℝ) := by
  have hN' : (2:ℝ)<N := by exact_mod_cast hN
  have htemp : gridPhase N (j+1)-gridPhase N j = 2*Real.pi/N := by
    unfold gridPhase
    push_cast
    ring
  have hpos : 0 < gridPhase N (j+1)-gridPhase N j := by rw [htemp]; positivity
  have hsmall : gridPhase N (j+1)-gridPhase N j < Real.pi := by
    rw [htemp,div_lt_iff₀ (by linarith : (0:ℝ)<N)]
    simpa only [mul_comm Real.pi] using mul_lt_mul_of_pos_left hN' Real.pi_pos
  have hge := Nat.succ_le_of_lt hj
  have hPa := abs_le.mp (gridProjection_enclosure p q (by omega : 0<N) hj.le)
  have hPb := abs_le.mp (gridProjection_enclosure p q (by omega : 0<N) hge)
  have hDa := abs_le.mp (gridProjection_enclosure q (-p) (by omega : 0<N) hj.le)
  have hDb := abs_le.mp (gridProjection_enclosure q (-p) (by omega : 0<N) hge)
  unfold gridDirectionCap
  apply directionCellCap_sound hpq (sub_pos.mp hpos) hsmall hl hu
  all_goals push_cast at *; linarith [hPa.2,hPb.2,hDa.1,hDa.2,hDb.1,hDb.2]

theorem gridTransferWeight_sound (p q : ℚ) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 16) {N j : ℕ} (hN : 2<N) (hj : j<N)
    {x : ℝ} (hl : gridPhase N j ≤ x) (hu : x ≤ gridPhase N (j+1)) :
    Real.exp ((t:ℝ)*dirProj (p:ℝ) (q:ℝ) x)/2 ≤
      ((compactWeightNat t (gridDirectionCap p q N j):ℝ)/compactScale) :=
  compactWeightNat_sound (gridDirectionCap_sound p q hpq hN hj hl hu)
    ((abs_le.mp (dirProj_abs hpq x)).2) ht0 ht1

def fixedScale : ℕ := 2^64

def fixedGridX (N j : ℕ) : ℕ :=
  (2 * 314159265358979323846 * j * fixedScale) / (10^20 * N)

private theorem fixedGridX_enclosure {N j : ℕ} (hN : 0<N) :
    (fixedGridX N j:ℝ)/fixedScale ≤ (gridPhaseQ N j:ℝ) ∧
      (gridPhaseQ N j:ℝ) ≤ (fixedGridX N j:ℝ)/fixedScale + 1/(fixedScale:ℝ) := by
  let A : ℕ := 2 * 314159265358979323846 * j * fixedScale
  let D : ℕ := 10^20 * N
  have hd : 0<D := by dsimp [D]; positivity
  have hdR : (0:ℝ)<D := by exact_mod_cast hd
  have hS : (0:ℝ)<fixedScale := by norm_num [fixedScale]
  have he : (gridPhaseQ N j:ℝ) = ((A:ℝ)/D)/fixedScale := by
    unfold gridPhaseQ axisP A D
    push_cast
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    field_simp [hS.ne',hn]
    ring
  have hLo := floorDiv_real_le A D hd
  have hHi : (A:ℝ)/D ≤ (A/D:ℕ)+1 := by
    apply (div_le_iff₀ hdR).mpr
    have hh : A < (A/D+1)*D := calc
      A = A % D+D*(A/D) := (Nat.mod_add_div _ _).symm
      _ < D+D*(A/D) := Nat.add_lt_add_right (Nat.mod_lt _ hd) _
      _ = _ := by ring
    exact_mod_cast hh.le
  rw [he]
  change ((A/D:ℕ):ℝ)/fixedScale ≤ _ ∧
    _ ≤ ((A/D:ℕ):ℝ)/fixedScale + 1/(fixedScale:ℝ)
  exact ⟨div_le_div_of_nonneg_right hLo hS.le, by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hHi hS.le⟩

private theorem gridAngle_pi {N j : ℕ} (hN : 0<N) (hj : j≤N) :
    0 ≤ gridPhase N j-(gridPhaseQ N j:ℝ) ∧
      gridPhase N j-(gridPhaseQ N j:ℝ) ≤ 2*(axisE:ℝ) := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hjR : (j:ℝ)≤N := by exact_mod_cast hj
  have hq1 : (j:ℝ)/N≤1 := (div_le_one hNR).mpr hjR
  have hq0 : 0≤(j:ℝ)/N := by positivity
  have hPlo : (axisP:ℝ)≤Real.pi := by
    exact (show (axisP:ℝ) ≤ 3.14159265358979323846 by norm_num [axisP]).trans Real.pi_gt_d20.le
  have hPhi : Real.pi-(axisP:ℝ)≤(axisE:ℝ) := by
    have hp := Real.pi_lt_d20
    norm_num [axisP,axisE]
    linarith
  unfold gridPhase gridPhaseQ
  push_cast
  rw [show 2*Real.pi*(j:ℝ)/N-2*(axisP:ℝ)*(j:ℝ)/N =
    2*(Real.pi-(axisP:ℝ))*((j:ℝ)/N) by ring]
  refine ⟨mul_nonneg (by linarith) hq0, ?_⟩
  have h := mul_le_mul_of_nonneg_left hq1 (show (0:ℝ)≤2*(Real.pi-(axisP:ℝ)) by linarith)
  linarith

private theorem fixedGridX_abs {N j : ℕ} (hN : 0<N) (hj : j≤N) :
    |(fixedGridX N j:ℝ)/fixedScale| ≤ 44/7 := by
  rw [abs_of_nonneg (by positivity)]
  refine (fixedGridX_enclosure hN).1.trans ?_
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hjR : (j:ℝ)≤N := by exact_mod_cast hj
  unfold gridPhaseQ
  push_cast
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left ((div_le_one hNR).mpr hjR) (by norm_num [axisP])).trans
    (by norm_num [axisP])

private theorem fixedGridX_distance {N j : ℕ} (hN : 0<N) (hj : j≤N) :
    |gridPhase N j-(fixedGridX N j:ℝ)/fixedScale| ≤ 2*(axisE:ℝ)+1/fixedScale := by
  have h := fixedGridX_enclosure (j:=j) hN
  have h' := gridAngle_pi hN hj
  rw [abs_of_nonneg (by linarith [h.1,h'.1])]
  linarith [h.2,h'.2]

def fixedTrigGridLo (N j : ℕ) : ℚ × ℚ :=
  let a := fixedTrigSum fixedScale (fixedGridX N j) true 24
  (((-a.cosHi-2:ℤ):ℚ)/fixedScale, ((-a.sinHi-2:ℤ):ℚ)/fixedScale)

def fixedTrigGridHi (N j : ℕ) : ℚ × ℚ :=
  let a := fixedTrigSum fixedScale (fixedGridX N j) false 24
  (((a.cosHi+2:ℤ):ℚ)/fixedScale, ((a.sinHi+2:ℤ):ℚ)/fixedScale)

theorem fixedTrigGrid_sound {N j : ℕ} (hN : 0<N) (hj : j≤N) :
    ((fixedTrigGridLo N j).1:ℝ) ≤ Real.cos (gridPhase N j) ∧
    Real.cos (gridPhase N j) ≤ ((fixedTrigGridHi N j).1:ℝ) ∧
    ((fixedTrigGridLo N j).2:ℝ) ≤ Real.sin (gridPhase N j) ∧
    Real.sin (gridPhase N j) ≤ ((fixedTrigGridHi N j).2:ℝ) := by
  have hpos : 0<fixedScale := by norm_num [fixedScale]
  let X := fixedGridX N j
  let θ := (X:ℝ)/fixedScale
  have hb : |θ|≤(44/7:ℝ) := fixedGridX_abs hN hj
  have hc := abs_le.mp (cos_rat_poly_enclosure (n:=24) hb (by norm_num))
  have hs := abs_le.mp (sin_rat_poly_enclosure (n:=24) hb (by norm_num))
  have hcl := fixedTrigLower_cos fixedScale X 24 hpos
  have hsl := fixedTrigLower_sin fixedScale X 24 hpos
  rw [neg_div] at hcl hsl
  have hch := fixedSignedUpper_cos fixedScale X 24 hpos
  have hsh := fixedSignedUpper_sin fixedScale X 24 hpos
  have hzc := fixedTrigSum_cos fixedScale X false 24
  have hzs := fixedTrigSum_sin fixedScale X false 24
  simp at hzc hzs
  rw [← hzc] at hch
  rw [← hzs] at hsh
  have hdist := fixedGridX_distance hN hj
  have hlc := abs_le.mp ((Real.abs_cos_sub_cos_le (gridPhase N j) θ).trans hdist)
  have hls := abs_le.mp ((Real.abs_sin_sub_sin_le (gridPhase N j) θ).trans hdist)
  have herr : (2:ℝ)*(44/7)^48/(Nat.factorial 48:ℝ)+2*(axisE:ℝ)+1/(fixedScale:ℝ) ≤ 2/(fixedScale:ℝ) := by
    norm_num [axisE,fixedScale,Nat.factorial]
  unfold fixedTrigGridLo fixedTrigGridHi
  dsimp only
  push_cast
  change _ ∧ _ ∧ _ ∧ _
  simp only [add_div,sub_div,neg_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hcl,hc.1,hlc.1,herr]
  · linarith only [hch,hc.2,hlc.2,herr]
  · linarith only [hsl,hs.1,hls.1,herr]
  · linarith only [hsh,hs.2,hls.2,herr]

def intervalProductLo (p l u:ℚ) : ℚ := p*(if 0≤p then l else u)
def intervalProductHi (p l u:ℚ) : ℚ := p*(if 0≤p then u else l)

private theorem intervalProduct_sound (p l u:ℚ) {x:ℝ} (hl : (l:ℝ)≤x) (hu : x≤u) :
    (intervalProductLo p l u:ℝ)≤(p:ℝ)*x ∧ (p:ℝ)*x≤(intervalProductHi p l u:ℝ) := by
  unfold intervalProductLo intervalProductHi
  push_cast
  by_cases hp : 0≤p
  · have h : (0:ℝ)≤p := by exact_mod_cast hp
    rw [ite_eq_left hp, ite_eq_left hp]
    exact ⟨mul_le_mul_of_nonneg_left hl h,mul_le_mul_of_nonneg_left hu h⟩
  · have h : (p:ℝ)≤0 := by exact_mod_cast le_of_not_ge hp
    rw [ite_eq_right hp, ite_eq_right hp]
    exact ⟨mul_le_mul_of_nonpos_left hu h,mul_le_mul_of_nonpos_left hl h⟩

def fixedProjLo (p q:ℚ) (N j:ℕ) : ℚ :=
  let l := fixedTrigGridLo N j
  let u := fixedTrigGridHi N j
  intervalProductLo p l.1 u.1+intervalProductLo q l.2 u.2

def fixedProjHi (p q:ℚ) (N j:ℕ) : ℚ :=
  let l := fixedTrigGridLo N j
  let u := fixedTrigGridHi N j
  intervalProductHi p l.1 u.1+intervalProductHi q l.2 u.2

theorem fixedProjection_sound (p q:ℚ) {N j:ℕ} (hN : 0<N) (hj : j≤N) :
    (fixedProjLo p q N j:ℝ) ≤ dirProj (p:ℝ) (q:ℝ) (gridPhase N j) ∧
    dirProj (p:ℝ) (q:ℝ) (gridPhase N j) ≤ (fixedProjHi p q N j:ℝ) := by
  obtain ⟨hcL,hcU,hsL,hsU⟩ := fixedTrigGrid_sound hN hj
  have c := intervalProduct_sound p _ _ hcL hcU
  have s := intervalProduct_sound q _ _ hsL hsU
  unfold fixedProjLo fixedProjHi dirProj
  push_cast
  exact ⟨add_le_add c.1 s.1,add_le_add c.2 s.2⟩

def fixedDirectionCap (p q:ℚ) (N j:ℕ) : ℚ :=
  directionCellCap (fixedProjHi p q N j) (fixedProjHi p q N (j+1))
    (fixedProjLo q (-p) N j) (fixedProjHi q (-p) N j)
    (fixedProjLo q (-p) N (j+1)) (fixedProjHi q (-p) N (j+1))

theorem fixedDirectionCap_sound (p q:ℚ) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    {N j : ℕ} (hN : 2<N) (hj : j<N) {x : ℝ}
    (hl : gridPhase N j ≤ x) (hu : x ≤ gridPhase N (j+1)) :
    dirProj (p:ℝ) (q:ℝ) x ≤ (fixedDirectionCap p q N j:ℝ) := by
  have hN' : (2:ℝ)<N := by exact_mod_cast hN
  have htemp : gridPhase N (j+1)-gridPhase N j = 2*Real.pi/N := by
    unfold gridPhase
    push_cast
    ring
  have hpos : 0 < gridPhase N (j+1)-gridPhase N j := by rw [htemp]; positivity
  have hsmall : gridPhase N (j+1)-gridPhase N j < Real.pi := by
    rw [htemp,div_lt_iff₀ (by linarith : (0:ℝ)<N)]
    simpa only [mul_comm Real.pi] using mul_lt_mul_of_pos_left hN' Real.pi_pos
  have hn : 0<N := by omega
  have hc1 := (fixedProjection_sound p q hn hj.le).2
  have hc2 := (fixedProjection_sound p q hn (Nat.succ_le_of_lt hj)).2
  have hd1 := fixedProjection_sound q (-p) hn hj.le
  have hd2 := fixedProjection_sound q (-p) hn (Nat.succ_le_of_lt hj)
  push_cast at hd1 hd2
  exact directionCellCap_sound hpq (sub_pos.mp hpos) hsmall hl hu _ _ _ _ _ _
    hc1 hc2 hd1.1 hd1.2 hd2.1 hd2.2

def fixedExpArg (t u:ℚ) : ℤ := ⌈t*compactCapRound u*fixedScale/16⌉

def fixedExpRem : ℕ := ceilDiv (fixedScale*17) (Nat.factorial 16*16)

def fixedExpUpperUnits (Z : ℤ) : ℕ :=
  ((fixedExpSum fixedScale Z.natAbs (decide (Z<0)) 16).upper+fixedExpRem).toNat

def fixedWeightNat (t u:ℚ) : ℕ :=
  ceilDiv ((fixedExpUpperUnits (fixedExpArg t u))^16*compactScale) (2*fixedScale^16)

theorem fixedExpUnits_sound {Z : ℤ} (hZ : |(Z:ℝ)/fixedScale|≤1) :
    Real.exp ((Z:ℝ)/fixedScale) ≤ (fixedExpUpperUnits Z:ℝ)/fixedScale := by
  have hS : 0<fixedScale := by norm_num [fixedScale]
  have hSr : (0:ℝ)<fixedScale := by exact_mod_cast hS
  have hSign : (if decide (Z<0) then -((Z.natAbs:ℝ)/fixedScale) else (Z.natAbs:ℝ)/fixedScale)
       = (Z:ℝ)/fixedScale := by
    by_cases h : Z<0
    · simp only [decide_eq_true h,↓reduceIte]
      have he : ((Z.natAbs:ℕ):ℤ) = -Z := Int.ofNat_natAbs_of_nonpos h.le
      have heR : (Z.natAbs:ℝ)=-(Z:ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) he
      rw [heR,neg_div,neg_neg]
    · simp only [decide_eq_false h,Bool.false_eq_true,↓reduceIte]
      have he : ((Z.natAbs:ℕ):ℤ) = Z := Int.natAbs_of_nonneg (le_of_not_gt h)
      have heR : (Z.natAbs:ℝ)=(Z:ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) he
      rw [heR]
  have ht := fixedExpSum_sound fixedScale Z.natAbs (decide (Z<0)) 16 hS
  rw [hSign] at ht
  have he := exp_taylor_upper (n:=16) hZ (by decide)
  have hrem : (17:ℝ)/(Nat.factorial 16*16:ℕ) ≤ (fixedExpRem:ℝ)/fixedScale := by
    apply (le_div_iff₀ hSr).mpr
    have hle := div_le_ceilDiv (fixedScale*17) (Nat.factorial 16*16) (by positivity)
    rw [div_mul_eq_mul_div]
    simpa only [fixedExpRem,Nat.cast_mul,Nat.cast_ofNat,mul_comm (17:ℝ)] using hle
  let U := (fixedExpSum fixedScale Z.natAbs (decide (Z<0)) 16).upper
  have hU : Real.exp ((Z:ℝ)/fixedScale) ≤ ((U+(fixedExpRem:ℤ):ℤ):ℝ)/fixedScale := by
    push_cast
    rw [add_div]
    apply he.trans
    have hh := add_le_add ht hrem
    norm_num [Nat.factorial,U] at hh ⊢
    exact hh
  have hz : 0≤U+(fixedExpRem:ℤ) := by
    have hh := (lt_div_iff₀ hSr).mp ((Real.exp_pos _).trans_le hU)
    rw [zero_mul] at hh
    exact_mod_cast hh.le
  have hu : ((fixedExpUpperUnits Z:ℕ):ℤ) = U+(fixedExpRem:ℤ) :=
    Int.toNat_of_nonneg hz
  have huR : (fixedExpUpperUnits Z:ℝ) = ((U+(fixedExpRem:ℤ):ℤ):ℝ) := by exact_mod_cast hu
  rwa [huR]

private theorem fixedExpArg_sound (t u:ℚ) (ht0 : 0≤t) (ht1 : t≤16) :
    (t:ℝ)*(compactCapRound u:ℝ)/16 ≤ (fixedExpArg t u:ℝ)/fixedScale ∧
      |(fixedExpArg t u:ℝ)/fixedScale| ≤ 1 := by
  let a : ℚ := t*compactCapRound u/16
  let z : ℤ := fixedExpArg t u
  have hSq : (0:ℚ)<fixedScale := by norm_num [fixedScale]
  have hSr : (0:ℝ)<fixedScale := by norm_num [fixedScale]
  have hAbsQ : |compactCapRound u| ≤ (1:ℚ) := by exact_mod_cast compactCapRound_abs u
  have hA : |a| ≤ 1 := by
    unfold a
    rw [abs_div,abs_of_pos (show (0:ℚ)<16 by norm_num),abs_mul,abs_of_nonneg ht0]
    apply (div_le_one (by norm_num : (0:ℚ)<16)).mpr
    exact (mul_le_mul ht1 hAbsQ (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have ha := abs_le.mp hA
  have hmul := mul_le_mul_of_nonneg_right ha.2 hSq.le
  have hlo := mul_le_mul_of_nonneg_right ha.1 hSq.le
  rw [one_mul] at hmul
  have hz : z = ⌈a*fixedScale⌉ := by
    unfold a z fixedExpArg
    congr 1
    ring
  have hz1 : z ≤ (fixedScale:ℤ) := by
    rw [hz,Int.ceil_le]
    simpa using hmul
  have hraw : a*fixedScale ≤ (z:ℚ) := by rw [hz]; exact Int.le_ceil _
  have hraw' : (t:ℝ)*(compactCapRound u:ℝ)/16*(fixedScale:ℝ)≤(z:ℝ) := by
    have hh : ((a*fixedScale:ℚ):ℝ)≤(z:ℝ) := by exact_mod_cast hraw
    unfold a at hh
    push_cast at hh
    exact hh
  have hz2Q : -(fixedScale:ℚ) ≤ (z:ℚ) := by simpa using hlo.trans hraw
  have hz2 : -(fixedScale:ℝ) ≤ (z:ℝ) := by exact_mod_cast hz2Q
  have hz1R : (z:ℝ) ≤ fixedScale := by exact_mod_cast hz1
  refine ⟨(le_div_iff₀ hSr).mpr hraw', ?_⟩
  rw [abs_le]
  exact ⟨(le_div_iff₀ hSr).mpr (by linarith), (div_le_one hSr).mpr hz1R⟩

theorem fixedWeightNat_sound {γ : ℝ} {t u : ℚ} (hγ : γ≤u) (h1 : γ≤1)
    (ht0 : 0≤t) (ht1 : t≤16) :
    Real.exp ((t:ℝ)*γ)/2 ≤ (fixedWeightNat t u:ℝ)/compactScale := by
  let z := fixedExpArg t u
  let B := fixedExpUpperUnits z
  have hT : (0:ℝ)≤t := by exact_mod_cast ht0
  have hr := mul_le_mul_of_nonneg_left (compactCapRound_sound hγ h1) hT
  have ha := fixedExpArg_sound t u ht0 ht1
  have hphase : (t:ℝ)*γ ≤ (16:ℝ)*((z:ℝ)/fixedScale) := by
    have ha0 : (t:ℝ)*(compactCapRound u:ℝ)/16 ≤ (z:ℝ)/fixedScale := ha.1
    linarith only [hr,ha0]
  have hA : |(z:ℝ)/fixedScale|≤1 := ha.2
  have hExp := fixedExpUnits_sound hA
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg ((z:ℝ)/fixedScale)) hExp 16
  have hp : Real.exp ((t:ℝ)*γ) ≤ (((B:ℝ)/fixedScale)^16) := by
    refine (Real.exp_le_exp.mpr hphase).trans ?_
    rw [show (16:ℝ)=((16:ℕ):ℝ) by rfl, Real.exp_nat_mul]
    exact hpow
  have hn : 0 < 2*fixedScale^16 := by norm_num [fixedScale]
  have hCs : (0:ℝ)<compactScale := by norm_num [compactScale]
  have hs : (0:ℝ)<fixedScale := by norm_num [fixedScale]
  apply (le_div_iff₀ hCs).mpr
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤2)) hCs.le).trans ?_
  have he : ((B:ℝ)/fixedScale)^16/2*compactScale =
      ((B^16*compactScale:ℕ):ℝ)/(2*fixedScale^16:ℕ) := by
    push_cast
    rw [div_pow]
    field_simp [hs.ne']
  rw [he]
  exact div_le_ceilDiv (B^16*compactScale) (2*fixedScale^16) hn

def fixedGridTransferWeight (p q t:ℚ) (N j:ℕ) : ℕ :=
  fixedWeightNat t (fixedDirectionCap p q N j)

theorem fixedGridTransferWeight_sound (p q : ℚ) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    {t : ℚ} (ht0 : 0≤t) (ht1 : t≤16) {N j : ℕ} (hN : 2<N) (hj : j<N)
    {x : ℝ} (hl : gridPhase N j ≤ x) (hu : x ≤ gridPhase N (j+1)) :
    Real.exp ((t:ℝ)*dirProj (p:ℝ) (q:ℝ) x)/2 ≤
      (fixedGridTransferWeight p q t N j:ℝ)/compactScale :=
  fixedWeightNat_sound (fixedDirectionCap_sound p q hpq hN hj hl hu)
    ((abs_le.mp (dirProj_abs hpq x)).2) ht0 ht1

end GBLinnikPureDir7.FP


