import GBLinnikMajorAnalyticBochner

open MeasureTheory Real Set Finset
namespace GBLinnikMajorAnalyticBochnerKernel

noncomputable def expKernel (a b x : ℝ) : ℂ :=
  Complex.exp ((-a*|x| : ℝ) + ((b*x : ℝ) : ℂ)*Complex.I)

private theorem expKernel_pos (a b x : ℝ) (hx : 0 ≤ x) :
    expKernel a b x = Complex.exp ((-(a:ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)) := by
  unfold expKernel
  rw [abs_of_nonneg hx]
  congr 1
  push_cast
  ring

private theorem expKernel_neg (a b x : ℝ) (hx : x ≤ 0) :
    expKernel a b x = Complex.exp (((a:ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)) := by
  unfold expKernel
  rw [abs_of_nonpos hx]
  congr 1
  push_cast
  ring

private theorem expKernel_Iic (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (expKernel a b) (Iic (0:ℝ)) := by
  refine (integrableOn_exp_mul_complex_Iic (a:= (a:ℂ)+(b:ℂ)*Complex.I) ?_ 0).congr_fun
    (fun x hx => (expKernel_neg a b x hx).symm) measurableSet_Iic
  simpa [Complex.add_re,Complex.mul_re] using ha

private theorem expKernel_Ioi (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (expKernel a b) (Ioi (0:ℝ)) := by
  refine (integrableOn_exp_mul_complex_Ioi (a:= -(a:ℂ)+(b:ℂ)*Complex.I) ?_ 0).congr_fun
    (fun x hx => (expKernel_pos a b x (mem_Ioi.mp hx).le).symm) measurableSet_Ioi
  simpa [Complex.add_re,Complex.mul_re] using neg_neg_of_pos ha

theorem expKernel_integrable (a b : ℝ) (ha : 0 < a) : Integrable (expKernel a b) := by
  have h := (expKernel_Iic a b ha).union (expKernel_Ioi a b ha)
  rwa [Iic_union_Ioi,integrableOn_univ] at h

theorem expKernel_integral (a b : ℝ) (ha : 0 < a) :
    (∫ x, expKernel a b x) = ((2*a/(a^2+b^2) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (expKernel_Iic a b ha) (expKernel_Ioi a b ha)]
  have hLeft : (∫ x in Iic (0:ℝ), expKernel a b x) =
      ∫ x in Iic (0:ℝ), Complex.exp (((a:ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)) :=
    setIntegral_congr_fun measurableSet_Iic (fun x hx => expKernel_neg a b x hx)
  have hRight : (∫ x in Ioi (0:ℝ), expKernel a b x) =
      ∫ x in Ioi (0:ℝ), Complex.exp ((-(a:ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => expKernel_pos a b x (mem_Ioi.mp hx).le)
  rw [hLeft,hRight,integral_exp_mul_complex_Iic,integral_exp_mul_complex_Ioi]
  · simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    push_cast
    have hp : (a:ℂ)+(b:ℂ)*Complex.I ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp [Complex.add_re,Complex.mul_re,ha.ne'] at hh
    have hm : -(a:ℂ)+(b:ℂ)*Complex.I ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp [Complex.add_re,Complex.mul_re,ha.ne'] at hh
    have hden : (a:ℂ)^2+(b:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show a^2+b^2 ≠ 0 by positivity)
    field_simp
    linear_combination (-2)*(a:ℂ)*(b:ℂ)^2*Complex.I_sq
  · simpa [Complex.add_re,Complex.mul_re] using neg_neg_of_pos ha
  · simpa [Complex.add_re,Complex.mul_re] using ha

theorem gram_eq (a b c x : ℝ) :
    expKernel (a/2) b x * star (expKernel (a/2) c x) = expKernel a (b-c) x := by
  unfold expKernel
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

/-- Exact Lorentzian row bound for the Laplace-weighted finite frequency sum. -/
theorem lorentz_energy {ι : Type*} (s : Finset ι) (a : ℝ) (ha : 0 < a)
    (freq : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (hB : ∀ i ∈ s, (∑ j ∈ s, 2*a/(a^2+(freq i-freq j)^2)) ≤ B) :
    (∫ x, ‖∑ i ∈ s, c i * expKernel (a/2) (freq i) x‖^2) ≤
      B * ∑ i ∈ s, ‖c i‖^2 := by
  apply GBLinnikMajorAnalyticBochner.gram_energy (k:=fun i j => 2*a/(a^2+(freq i-freq j)^2))
  · intro i _ j _
    simp_rw [gram_eq]
    exact expKernel_integrable _ _ ha
  · intro i _ j _
    simp_rw [gram_eq]
    rw [expKernel_integral _ _ ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  · intro i _ j _
    rw [show (freq j-freq i)^2 = (freq i-freq j)^2 by ring]
  · exact hB

end GBLinnikMajorAnalyticBochnerKernel

#print axioms GBLinnikMajorAnalyticBochnerKernel.expKernel_integral

#print axioms GBLinnikMajorAnalyticBochnerKernel.lorentz_energy
