import GBLinnikMajorAnalyticCompactRamanujan

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticCompactRiemann
set_option maxHeartbeats 850000
open GBLinnikMajorAnalyticCompactTransfer
open GBLinnikMajorAnalyticFourierTransfer (osc)
open GBLinnikMajorAnalyticLaplace (step)
open GBLinnikFourier
noncomputable section

/-- Right-endpoint Riemann comparison in the normalization of the main sum:
the interval mesh cancels the outside factor N. -/
theorem riemann_bound (N : ℕ) (hN : 0<N) (f : ℝ→ℂ) (hf : Continuous f)
    {C : ℝ} (hC : 0≤C) (hlip : ∀ a b, ‖f a-f b‖ ≤ C*|a-b|) :
    ‖(∑ n ∈ range N, f ((n+1:ℕ)/((N:ℝ)))) - (N:ℂ)*(∫ x in (0:ℝ)..1, f x)‖ ≤ C := by
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  let x (n : ℕ) : ℝ := (n:ℝ)/N
  have hadd (n : ℕ) : x (n+1)-x n = 1/(N:ℝ) := by unfold x; push_cast; ring
  have hmon (n : ℕ) : x n≤x (n+1) := by linarith [hadd n,one_div_pos.mpr hNr]
  have hsum : (∑ n ∈ range N, ∫ t in x n..x (n+1), f t) = ∫ t in (0:ℝ)..1, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a:=x) (n:=N)
      (fun k _ => hf.intervalIntegrable (μ:=volume) (x k) (x (k+1)))
    simpa [x, hNr.ne'] using h
  have he (n : ℕ) : (∫ t in x n..x (n+1), (f (x (n+1))-f t)) =
        ((1/(N:ℝ):ℝ):ℂ)*f (x (n+1)) - (∫ t in x n..x (n+1), f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const,hadd,Complex.real_smul]
  have hEq :
      (∑ n ∈ range N, f (x (n+1))) - (N:ℂ)*(∫ t in (0:ℝ)..1, f t) =
       ∑ n ∈ range N, (N:ℂ)*(∫ t in x n..x (n+1), (f (x (n+1))-f t)) := by
    simp_rw [he,mul_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
    rw [sum_sub_distrib, ← Finset.mul_sum (f:=fun n => ∫ t in x n..x (n+1), f t),hsum]
    have hnz : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
    simp only [← mul_assoc,one_div,mul_inv_cancel₀ hnz,one_mul]
  change ‖(∑ n ∈ range N, f (x (n+1))) - _‖≤C
  rw [hEq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ range N, C/(N:ℝ) := by
      apply sum_le_sum
      intro n _
      rw [norm_mul,Complex.norm_natCast]
      have hB := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=x n) (b:=x (n+1)) (f:=fun t => f (x (n+1))-f t) (C:=C/(N:ℝ)) (by
          intro t ht
          rw [uIoc_of_le (hmon n)] at ht
          apply (hlip _ _).trans
          rw [abs_of_nonneg (sub_nonneg.mpr ht.2), ← mul_one_div]
          exact mul_le_mul_of_nonneg_left (by linarith [ht.1,hadd n]) hC)
      rw [hadd,abs_of_nonneg (one_div_pos.mpr hNr).le] at hB
      apply (mul_le_mul_of_nonneg_left hB hNr.le).trans_eq
      field_simp
    _ = C := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp

def smooth (δ x : ℝ) : ℂ := ((Real.sin (Real.pi*x)^2:ℝ):ℂ)*osc (δ*x)

lemma osc_norm (x : ℝ) : ‖osc x‖=1 := by
  unfold osc step
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma osc_diff (x y : ℝ) : ‖osc x-osc y‖≤2*Real.pi*|x-y| := by
  have hA : osc x = osc y*osc (x-y) := by
    unfold osc
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  calc
    _ = ‖osc (x-y)-1‖ := by rw [hA,← mul_sub_one,norm_mul,osc_norm,one_mul]
    _ ≤ _ := by
      unfold osc step
      have he : (2 * (Real.pi : ℂ) * Complex.I) * ((x-y:ℝ):ℂ) =
          Complex.I * ((2*Real.pi*(x-y):ℝ):ℂ) := by push_cast; ring
      rw [he]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]

lemma smooth_lipschitz (δ x y : ℝ) :
    ‖smooth δ x-smooth δ y‖ ≤ (2*Real.pi*(1+|δ|))*|x-y| := by
  let S (x : ℝ) := Real.sin (Real.pi*x)^2
  have s0 (x : ℝ) : 0≤S x := sq_nonneg _
  have s1 (x : ℝ) : S x≤1 := Real.sin_sq_le_one _
  have hd : |S x-S y|≤2*Real.pi*|x-y| := by
    unfold S
    rw [sq_sub_sq,abs_mul]
    have h := Real.abs_sin_sub_sin_le (Real.pi*x) (Real.pi*y)
    rw [← mul_sub, abs_mul,abs_of_nonneg Real.pi_pos.le] at h
    have ht : |Real.sin (Real.pi*x)+Real.sin (Real.pi*y)|≤2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (Real.pi*x),Real.abs_sin_le_one (Real.pi*y)])
    nlinarith only [mul_le_mul h ht (abs_nonneg _) (by positivity : 0≤Real.pi*|x-y|)]
  have h2 := osc_diff (δ*x) (δ*y)
  rw [← mul_sub,abs_mul] at h2
  unfold smooth
  change ‖(S x:ℂ)*osc (δ*x)-(S y:ℂ)*osc (δ*y)‖ ≤ _
  rw [show (S x:ℂ)*osc (δ*x)-(S y:ℂ)*osc (δ*y) =
    ((S x:ℂ)-(S y:ℂ))*osc (δ*x)+(S y:ℂ)*(osc (δ*x)-osc (δ*y)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,osc_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (s0 y)]
  have he := mul_le_of_le_one_left (norm_nonneg (osc (δ*x)-osc (δ*y))) (s1 y)
  linarith only [hd,he,h2]

def discreteMain (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ range N, ((Real.sin (Real.pi*((n+1:ℕ):ℝ)/N)^2:ℝ):ℂ)*wave ((n+1:ℕ):ℤ) β

/-- The exact printed discrete sine² main sum differs from the principal pole
model by a controlled Riemann residual, uniformly in the physical β. -/
theorem principal_discrete_error (N : ℕ) (hN : 0<N) (β : ℝ) :
    ‖discreteMain N β-(N:ℂ)*main ((N:ℝ)*β)‖ ≤ 2*Real.pi*(1+|(N:ℝ)*β|) := by
  let δ := (N:ℝ)*β
  have hC : Continuous (smooth δ) := by unfold smooth osc; fun_prop
  have hr := riemann_bound N hN (smooth δ) hC (by positivity) (smooth_lipschitz δ)
  have hEq (n : ℕ) :
      smooth δ ((n+1:ℕ)/((N:ℝ))) =
        ((Real.sin (Real.pi*((n+1:ℕ):ℝ)/N)^2:ℝ):ℂ)*wave ((n+1:ℕ):ℤ) β := by
    have hNp : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hSin : Real.pi*(((n+1:ℕ):ℝ)/N)=Real.pi*((n+1:ℕ):ℝ)/N := by ring
    unfold smooth
    rw [hSin]
    apply congrArg (fun z : ℂ => ((Real.sin (Real.pi*((n+1:ℕ):ℝ)/N)^2:ℝ):ℂ)*z)
    unfold osc step wave δ
    apply congrArg Complex.exp
    push_cast
    field_simp [hNp]
    <;> ring
  simp_rw [hEq] at hr
  exact hr


end
end GBLinnikMajorAnalyticCompactRiemann
#print axioms GBLinnikMajorAnalyticCompactRiemann.riemann_bound

#print axioms GBLinnikMajorAnalyticCompactRiemann.principal_discrete_error
