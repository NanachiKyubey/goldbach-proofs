import Mathlib

private theorem shiftedMomentPoint (d : ℕ) (hd : d ≤ 12) (h z : ℂ) :
    (h * (z ^ (12-d) * ((z - 1/5) / (4/5)) ^ d)).re =
      ∑ r ∈ Finset.range (d+1),
        ((Nat.choose d r : ℝ)*(-1/5:ℝ)^r/(4/5:ℝ)^d) * (h*z^(12-r)).re := by
  let c (r : ℕ) : ℝ := (Nat.choose d r : ℝ) * (-1/5:ℝ)^r / (4/5:ℝ)^d
  have hm : h * (z^(12-d) * ((z - 1/5) / (4/5))^d) =
      ∑ r ∈ Finset.range (d+1), (c r : ℂ) * (h*z^(12-r)) := by
    rw [div_pow, show z - 1/5 = (-1/5:ℂ) + z by ring, add_pow, Finset.sum_div,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrle := Finset.mem_range.mp hr
    rw [show 12-r = (12-d)+(d-r) by omega, pow_add]
    dsimp [c]
    push_cast
    ring
  rw [hm, Complex.re_sum]
  exact Finset.sum_congr rfl fun r _ => Complex.re_ofReal_mul (c r) (h*z^(12-r))

theorem Conjectures.Cuts.Task6e09701433da33e11e22a7e1 : (∀ x1 ≤ (12 : ℕ), ∀ (x3 x4 : ℝ → ℂ), Continuous x3 → Continuous x4 → ∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x7 * (x4 x7 ^ ((12 : ℕ) - x1) * ((x4 x7 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x1)).re = ∑ x7 ∈ Finset.range (x1 + (1 : ℕ)), ↑(x1.choose x7) * (-1 / 5 : ℝ) ^ x7 / (4 / 5 : ℝ) ^ x1 * ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x8 * x4 x8 ^ ((12 : ℕ) - x7)).re) := by
  intro d hd H G hH hG
  let c (r : ℕ) : ℝ := (Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d
  let moment (r : ℕ) (t : ℝ) : ℝ := (H t * G t ^ (12-r)).re
  have hI (r : ℕ) : IntervalIntegrable (fun t => c r * moment r t)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp (hH.mul (hG.pow (12-r))))).intervalIntegrable 0 1
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ r ∈ Finset.range (d+1), c r * moment r t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact shiftedMomentPoint d hd (H t) (G t)
    _ = ∑ r ∈ Finset.range (d+1), ∫ t in (0 : ℝ)..1, c r * moment r t :=
      intervalIntegral.integral_finsetSum (fun r _ => hI r)
    _ = _ := by simp only [c, moment, intervalIntegral.integral_const_mul]
