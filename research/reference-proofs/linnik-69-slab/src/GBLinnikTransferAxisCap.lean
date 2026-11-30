import GBLinnikTransferWeights
import Mathlib.Analysis.Real.Pi.Bounds

namespace GBLinnikTransfer
open Finset

private theorem cos_cell_left {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1/2) :
    Real.cos (2*Real.pi*x) ≤ Real.cos (2*Real.pi*y) := by
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_
    (mul_le_mul_of_nonneg_left hxy (by positivity))
  have he := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity)
  linarith

/-- Exact maximum on an axis-aligned cell: take the endpoint closer to 0 or 1. -/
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

#print axioms axis_cell_endpoint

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

#print axioms cos_rat_poly_enclosure
end GBLinnikTransfer
