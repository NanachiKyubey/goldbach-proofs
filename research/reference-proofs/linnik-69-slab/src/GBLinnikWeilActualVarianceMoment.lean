import GBLinnikWeilActualVarianceDecay
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace GBLinnikWeilActualArchimedean
open Real GBLinnikMinorWeilCos GBLinnikWeilActualDecay GBLinnikWeilFormula
open GBLinnikWeilPrimeBridge GBLinnikMinorPoisson
noncomputable section

private def ρ (V : ℝ) (t : ℝ) : ℂ := (η V 0 t:ℂ)
private def κ : ℝ := -1/(2*π)
private def D (f : ℝ → ℂ) (t : ℝ) : ℂ := (-2*(π:ℂ)*Complex.I*t)*f t
private def F (f : ℝ → ℂ) (x : ℝ) := 𝓕 f (κ*x)

private theorem W_eq_F (V : ℝ) (hv : 0 < V) : W V = F (ρ V) := by
  have hT : test 0 0 (Wreal V) = W V := by
    unfold test
    simp [W_cast]
  have hcont : Continuous (W V) := by rw [← W_cast]; exact Complex.continuous_ofReal.comp (W_cont V hv)
  have hW : Integrable (W V) := hT ▸ test_integrable 0 0 V hv
  have hF : Integrable (𝓕 (W V)) := hT ▸ test_fourier_integrable 0 0 V hv
  funext x
  have hi := inversion (W V) hcont hW hF (-x)
  rw [neg_neg,Complex.real_smul] at hi
  have hJ (t : ℝ) : J (W V) t = (weilHatWidth V t:ℂ) := by
    unfold J
    rw [W_eq_corrWidth V hv, corr_width_fourier V t hv]
  have hI : (2*π:ℂ)*F (ρ V) x = ∫ t, J (W V) t * e (-x) t := by
    unfold F
    rw [fourier_as_integral, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [hJ]
    have he : phase (κ*x) t = e (-x) t := by
      unfold phase e κ
      have hπ := pi_ne_zero
      rw [show -2*π*(-1/(2*π)*x)*t = -(t* -x) by field_simp]
    rw [he]
    unfold ρ η
    rw [sub_zero,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have hv' : (2*(π:ℂ)) ≠ 0 := by exact_mod_cast (show (2*π:ℝ) ≠ 0 by positivity)
    field_simp
  have hv' : (2*(π:ℂ)) ≠ 0 := by exact_mod_cast (show (2*π:ℝ) ≠ 0 by positivity)
  apply mul_left_cancel₀ hv'
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using hi.symm.trans hI.symm

private theorem D_integrable (V : ℝ) (hv : 0 < V) : Integrable (D (ρ V)) := by
  have h := (eta_moment_integrable V hv 1 (by decide)).ofReal.const_mul (-2*(π:ℂ)*Complex.I)
  convert h using 1
  funext t
  change (-2*(π:ℂ)*Complex.I*(t:ℂ))*(η V 0 t:ℂ) =
      (-2*(π:ℂ)*Complex.I)*((t^1*η V 0 t:ℝ):ℂ)
  push_cast
  ring

private theorem D2_integrable (V : ℝ) (hv : 0 < V) : Integrable (D (D (ρ V))) := by
  have h := (eta_moment_integrable V hv 2 (by decide)).ofReal.const_mul ((-2*(π:ℂ)*Complex.I)^2)
  convert h using 1
  funext t
  change (-2*(π:ℂ)*Complex.I*(t:ℂ))*((-2*(π:ℂ)*Complex.I*(t:ℂ))*(η V 0 t:ℂ)) =
      (-2*(π:ℂ)*Complex.I)^2*((t^2*η V 0 t:ℝ):ℂ)
  push_cast
  ring

private theorem xρ_integrable (V : ℝ) (hv : 0 < V) :
    Integrable (fun t : ℝ => t • ρ V t) := by
  have hh : Integrable (fun t : ℝ => ((t^1*η V 0 t:ℝ):ℂ)) :=
    (eta_moment_integrable V hv 1 (by decide)).ofReal
  simpa [ρ,Complex.real_smul,pow_one] using hh

private theorem xDρ_integrable (V : ℝ) (hv : 0 < V) :
    Integrable (fun t : ℝ => t • D (ρ V) t) := by
  have h := (eta_moment_integrable V hv 2 (by decide)).ofReal.const_mul (-2*(π:ℂ)*Complex.I)
  convert h using 1
  funext t
  rw [Complex.real_smul]
  change (t:ℂ)*((-2*(π:ℂ)*Complex.I*(t:ℂ))*(η V 0 t:ℂ)) =
      (-2*(π:ℂ)*Complex.I)*((t^2*η V 0 t:ℝ):ℂ)
  push_cast
  ring

private theorem F_deriv (f : ℝ → ℂ) (hf : Integrable f)
    (hxf : Integrable (fun x : ℝ => x • f x)) (u : ℝ) :
    HasDerivAt (F f) (F (D f) u*(κ:ℂ)) u := by
  have hscale : HasDerivAt (fun x : ℝ => κ*x) κ u := by
    simpa only [id,mul_one] using (hasDerivAt_id u).const_mul κ
  have h := (Real.hasDerivAt_fourier hf hxf (κ*u)).scomp u hscale
  convert h using 1
  · rfl
  · simp only [F,smul_eq_mul,Complex.real_smul]
    change 𝓕 (D f) (κ*u)*(κ:ℂ) = (κ:ℂ)*𝓕 (D f) (κ*u)
    exact mul_comm _ _

private theorem equal_derivatives_open {f g f' g' : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (he : EqOn f g s)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) :
    EqOn f' g' s := by
  intro x hx
  have h : g =ᶠ[𝓝 x] f := (he.symm).eventuallyEq_of_mem (hs.mem_nhds hx)
  exact ((hf x).congr_of_eventuallyEq h).unique (hg x)

theorem eta_second_moment (V : ℝ) (hv : 0 < V) :
    (∫ t, t^2*η V 0 t) = (π/V)^2 := by
  let f := ρ V
  let F1 := fun x => F (D f) x*(κ:ℂ)
  let F2 := fun x => (F (D (D f)) x*(κ:ℂ))*(κ:ℂ)
  have h₀ : ∀ x, HasDerivAt (F f) (F1 x) x :=
    F_deriv f ((eta_integrable V 0 hv).ofReal) (xρ_integrable V hv)
  have h₁ : ∀ x, HasDerivAt F1 (F2 x) x := by
    intro x
    exact (F_deriv (D f) (D_integrable V hv) (xDρ_integrable V hv) x).mul_const (κ:ℂ)
  have hW₀ (x : ℝ) : HasDerivAt (fun u => (W0 V u:ℂ)) (W1 V x:ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (W0_deriv hv x)
  have hW₁ (x : ℝ) : HasDerivAt (fun u => (W1 V u:ℂ)) (W2 V x:ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (W1_deriv V x)
  have he₀ : EqOn (F f) (fun x => (W0 V x:ℂ)) (Ioo 0 V) := by
    intro x hx
    change F (ρ V) x = _
    rw [← congrFun (W_eq_F V hv) x]
    unfold W
    rw [indicator_of_mem (show x ∈ Icc (-V) V from ⟨by linarith [hx.1],hx.2.le⟩),
      abs_of_pos hx.1]
  have he₁ := equal_derivatives_open isOpen_Ioo he₀ h₀ hW₀
  have he₂ := equal_derivatives_open isOpen_Ioo he₁ h₁ hW₁
  have hTem : Continuous (𝓕 (D (D f))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (D2_integrable V hv)
  have h2c : Continuous F2 :=
    ((hTem.comp (continuous_const.mul continuous_id)).mul continuous_const).mul continuous_const
  have h2w : Continuous (fun x => (W2 V x:ℂ)) := by unfold W2; fun_prop
  have hE := he₂.closure h2c h2w
  have hmem : (0:ℝ) ∈ closure (Ioo 0 V) := by rw [closure_Ioo hv.ne]; exact ⟨le_rfl,hv.le⟩
  have hEq := hE hmem
  have hFormula : F2 0 = -((∫ t : ℝ, t^2*η V 0 t : ℝ):ℂ) := by
    unfold F2 F
    rw [mul_zero,fourier_as_integral]
    have hp (t : ℝ) : phase 0 t = 1 := by simp [phase]
    simp_rw [hp,one_mul]
    rw [← integral_mul_const,← integral_mul_const]
    have he (t : ℝ) : (D (D f) t*(κ:ℂ))*(κ:ℂ) = -((t^2*η V 0 t:ℝ):ℂ) := by
      unfold f D ρ κ
      push_cast
      have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [he]
    rw [integral_neg]
    have hInt : (∫ t : ℝ, ((t^2*η V 0 t:ℝ):ℂ)) = ((∫ t : ℝ, t^2*η V 0 t : ℝ):ℂ) :=
      integral_complex_ofReal
    exact congrArg Neg.neg hInt
  rw [hFormula] at hEq
  have hW2 : W2 V 0 = -(π/V)^2 := by unfold W2 b; simp
  have h := congrArg Complex.re hEq
  change (-((∫ t : ℝ, t^2*η V 0 t : ℝ):ℂ)).re = ((W2 V 0):ℂ).re at h
  rw [Complex.neg_re,Complex.ofReal_re,Complex.ofReal_re,hW2] at h
  exact neg_inj.mp h

#print axioms eta_second_moment
end
end GBLinnikWeilActualArchimedean
