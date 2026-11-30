import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate

private noncomputable def wave (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private theorem wave_mirror (k b : ℤ) (t : ℝ) :
    wave ((k:ℝ)*((b:ℝ)-t)) = conj (wave ((k:ℝ)*t)) := by
  unfold wave
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  rw [show 2*(Real.pi:ℂ)*Complex.I*((k:ℂ)*((b:ℂ)-(t:ℂ))) =
    ((k*b:ℤ):ℂ)*(2*Real.pi*Complex.I) + 2*Real.pi*(-Complex.I)*((k:ℂ)*(t:ℂ)) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private theorem weighted_mirror {ι : Type*} (s : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (b : ℤ) (t : ℝ) :
    (∑ i ∈ s, (a i:ℂ) * wave ((k i:ℝ)*((b:ℝ)-t))) =
    conj (∑ i ∈ s, (a i:ℂ) * wave ((k i:ℝ)*t)) := by
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  simpa only [Int.cast_natCast, map_mul, Complex.conj_ofReal] using
    congrArg (fun z : ℂ => (a i:ℂ)*z) (wave_mirror (k i : ℤ) b t)

private theorem interval_identity (f : ℝ → ℝ) (hc : Continuous f)
    (href : ∀ (b : ℤ) t, f ((b:ℝ)-t) = f t) (h : ℝ) :
    (∫ t in (0:ℝ)..1, f t) - (∫ t in -h..h, f t) =
      2*((∫ t in h..(1/2-h), f t)+(∫ t in (1/2-h)..(1/2), f t)) := by
  have hr : (∫ t in (1/2:ℝ)..1, f t) = ∫ t in (0:ℝ)..(1/2), f t := by
    calc
      _ = ∫ t in (0:ℝ)..(1/2), f (1-t) := by rw [intervalIntegral.integral_comp_sub_left]; norm_num
      _ = _ := by apply intervalIntegral.integral_congr; intro t _; simpa using href 1 t
  have hl : (∫ t in -h..0, f t) = ∫ t in (0:ℝ)..h, f t := by
    calc
      _ = ∫ t in (0:ℝ)..h, f (0-t) := by rw [intervalIntegral.integral_comp_sub_left]; simp
      _ = _ := by apply intervalIntegral.integral_congr; intro t _; simpa using href 0 t
  have add (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (a:=a) (b:=b))
    (hc.intervalIntegrable (μ:=volume) (a:=b) (b:=c))
  linarith only [add 0 (1/2) 1, add (-h) 0 h, add 0 h (1/2), add h (1/2-h) (1/2), hr,hl]

theorem Conjectures.Cuts.Task0ba47128762e23ec566ea1cd : (∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       have x4 : ℕ → ℝ := fun (x4 : ℕ) => ArithmeticFunction.vonMangoldt x4 * Real.sin (Real.pi * ↑x4 / ↑x1) ^ (2 : ℕ);       have x5 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));       have x6 : ℕ → ℝ := fun (x6 : ℕ) => if x6 = (1 : ℕ) ∨ x6 = x5 then (1 / 3 : ℝ) else if x6 = (2 : ℕ) ∨ x6 + (1 : ℕ) = x5 then (2 / 3 : ℝ) else (1 : ℝ);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);       have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x1, ↑(x4 x9) * x7 (↑x9 * x8);       have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x5, ↑(x6 (↑x10 + (1 : ℕ)) / ↑(x5 - (2 : ℕ))) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);       have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (x8 x11 ^ (2 : ℕ) * x7 (-(↑x1 * x11)) * (x9 x11 ^ ((12 : ℕ) - x10) * ((x9 x11 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x10)).re;       have x11 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x1);       ∀ (x12 : ℕ), (7 : ℕ) ≤ x12 → x12 ≤ (10 : ℕ) → (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), x10 x12 x15) - ∫ (x15 : ℝ) in -x11..x11, x10 x12 x15 = (2 : ℝ) * ((∫ (x15 : ℝ) in x11..(1 / 2 : ℝ) - x11, x10 x12 x15) + ∫ (x15 : ℝ) in (1 / 2 : ℝ) - x11..(1 / 2 : ℝ), x10 x12 x15)) := by
  intro n _ _ w L taper E S W integrand h d _ _
  apply interval_identity (integrand d)
  · dsimp [integrand,S,W,E]; fun_prop
  intro b t
  have hS : S ((b:ℝ)-t) = conj (S t) :=
    weighted_mirror (Icc 1 n) w (fun k => k) b t
  have hW : W ((b:ℝ)-t) = conj (W t) :=
    weighted_mirror univ (fun k : Fin L => taper (k+1)/(L-2:ℕ))
      (fun k : Fin L => 2^(k.val+1)) b t
  have hm : E (-((n:ℝ)*((b:ℝ)-t))) = conj (E (-((n:ℝ)*t))) := by
    simpa only [E,wave,Int.cast_neg, Int.cast_natCast, neg_mul] using wave_mirror (-(n:ℤ)) b t
  have H : ∀ s z phase : ℂ,
      ((conj s)^2 * conj phase * ((conj z)^(12-d) * ((conj z - 1/5)/(4/5))^d)).re =
      (s^2 * phase * (z^(12-d) * ((z-1/5)/(4/5))^d)).re := by
    intro s z phase
    have hh := Complex.conj_re (s^2 * phase * (z^(12-d) * ((z-1/5)/(4/5))^d))
    simpa only [map_mul, map_pow, map_div₀, map_sub, map_one, map_ofNat] using hh
  simpa only [integrand,hS,hW,hm] using H (S t) (W t) (E (-((n:ℝ)*t)))
