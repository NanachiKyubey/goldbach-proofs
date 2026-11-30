import GBLinnikWeilDigammaSharp
import GBLinnikWeilDecompAssembly

open Filter Finset MeasureTheory Complex
open scoped Topology
namespace GBLinnikWeilDigammaSharp
open Real GBLinnikDigammaUpper GBLinnikWeilDigammaPair GBLinnikWeilDecompAssembly

private theorem euler_real_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Real.log (n:ℝ) - ∑ j ∈ range (n+1), A z.re z.im j) atTop
      (𝓝 (Complex.digamma z).re) := by
  have H := Complex.continuous_re.continuousAt.tendsto.comp
    (GBLinnikWeilDigammaEuler.tendsto_euler_digamma hz)
  have h (j : ℕ) : ((z+(j:ℂ))⁻¹).re = A z.re z.im j := by
    rw [Complex.inv_re,Complex.normSq_apply]
    simp [A,pow_two]
  convert H using 1
  funext n
  simp only [Function.comp_apply,Complex.sub_re,Complex.log_re,Complex.norm_natCast,
    Complex.re_sum,h]

theorem digamma_re_im_even {z w : ℂ} (hz : 0 < z.re)
    (hR : w.re = z.re) (hI : w.im = -z.im) :
    (Complex.digamma w).re = (Complex.digamma z).re := by
  have h := euler_real_limit (z := w) (hR ▸ hz)
  rw [hR,hI] at h
  simp only [A,neg_sq] at h
  exact tendsto_nhds_unique h (euler_real_limit hz)

private theorem cos_sin_quarter (y : ℝ) :
    Complex.sin ((π/4:ℝ)+(y:ℂ)*I) =
        ((Real.sqrt 2/2*Real.cosh y:ℝ):ℂ) + ((Real.sqrt 2/2*Real.sinh y:ℝ):ℂ)*I ∧
    Complex.cos ((π/4:ℝ)+(y:ℂ)*I) =
        ((Real.sqrt 2/2*Real.cosh y:ℝ):ℂ) - ((Real.sqrt 2/2*Real.sinh y:ℝ):ℂ)*I := by
  constructor
  · rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.sin_pi_div_four,Real.cos_pi_div_four]
    push_cast
    rfl
  · rw [Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.sin_pi_div_four,Real.cos_pi_div_four]
    push_cast
    rfl

theorem cot_quarter_re_nonneg (y : ℝ) :
    0 ≤ (Complex.cot ((π/4:ℝ)+(y:ℂ)*I)).re := by
  obtain ⟨hs,hc⟩ := cos_sin_quarter y
  let A := Real.sqrt 2/2*Real.cosh y
  let B := Real.sqrt 2/2*Real.sinh y
  have h₀ : A^2-B^2 = (Real.sqrt 2/2)^2 := by
    calc
      _ = (Real.sqrt 2/2)^2*(Real.cosh y ^2-Real.sinh y^2) := by unfold A B; ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq,mul_one]
  unfold Complex.cot
  rw [Complex.div_re,hs,hc]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero,sub_zero,Complex.add_im,Complex.sub_im,
    Complex.mul_I_im,zero_add,zero_sub]
  rw [← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  change 0 ≤ A*A+-B*B
  nlinarith only [h₀,sq_nonneg (Real.sqrt 2/2)]

theorem parity_log_bound (t p : ℝ) (hp : p=0 ∨ p=1) :
    (Complex.digamma (z (1/2+p) t)).re ≤ Real.log (t^2+9/4)/2-Real.log 2 := by
  have h₀ (s : ℝ) : (z (1/2+1) s).re = 3/4 := by rw [z_re]; norm_num
  have h₁ (s : ℝ) : (z (1/2+1) s).im = s/2 := by simp [z]
  have hδ : (Complex.digamma (z (1/2+1) t)).re ≤ Real.log (t^2+9/4)/2-Real.log 2 := by
    have h := digamma_re_le (z:=z (1/2+1) t) (h₀ t ▸ (by norm_num : (1/2:ℝ) ≤ 3/4))
    rw [h₀,h₁,show (3/4:ℝ)^2+(t/2)^2=(t^2+9/4)/2^2 by ring,
      Real.log_div (by positivity) (by norm_num),Real.log_pow] at h
    linarith
  rcases hp with rfl | rfl
  · let u := z (1/2+0) t
    let v := z (1/2+1) t
    have hu : u.re = 1/4 := by unfold u; rw [z_re]; norm_num
    have hui : u.im = t/2 := by simp [u,z]
    have hpole : ∀ n : ℤ, u ≠ n := by
      intro n he
      have h := congrArg Complex.re he
      rw [hu,Complex.intCast_re] at h
      have h' : 0 < n := by exact_mod_cast (show (0:ℝ) < (n:ℝ) by linarith)
      have hn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
      linarith
    have hx := Complex.digamma_one_sub hpole
    have hRe := congrArg Complex.re hx
    have hc : (π:ℂ)*u = ((π/4:ℝ):ℂ)+ ((π*(t/2):ℝ):ℂ)*I := by
      unfold u z
      push_cast
      ring
    have hCn := cot_quarter_re_nonneg (π*(t/2))
    have hRv : (1-u).re = v.re := by
      change (1-u).re = (z (1/2+1) t).re
      rw [h₀,Complex.sub_re,Complex.one_re,hu]
      norm_num
    have hIv : (1-u).im = -v.im := by
      change (1-u).im = -(z (1/2+1) t).im
      rw [h₁,Complex.sub_im,Complex.one_im,hui,zero_sub]
    have hswap := digamma_re_im_even (z:=v) (w:=1-u) (by rw [show v.re=3/4 from h₀ t]; norm_num) hRv hIv
    rw [hswap,Complex.add_re,hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hRe
    have hP := mul_nonneg Real.pi_pos.le hCn
    exact (show (Complex.digamma u).re ≤ (Complex.digamma v).re by linarith only [hRe,hP]).trans hδ
  · exact hδ

#print axioms parity_log_bound
end GBLinnikWeilDigammaSharp
