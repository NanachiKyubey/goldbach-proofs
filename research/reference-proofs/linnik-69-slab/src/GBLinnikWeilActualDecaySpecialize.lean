import GBLinnikWeilActualDecayBound
import GBLinnikWeilFormula

open MeasureTheory Set Complex
open scoped FourierTransform
namespace GBLinnikWeilActualDecay
open Real GBLinnikWeilPrimeBridge GBLinnikWeilFormula
open GBLinnikWeilDecompAssembly
open GBLinnikWeilDigammaPair GBLinnikWeilDigammaActual
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
noncomputable section

def Wreal (V : ℝ) : ℝ → ℝ := (Icc (-V) V).indicator (fun x => W0 V |x|)

theorem W_cast (V : ℝ) : (fun u => (Wreal V u:ℂ)) = W V := by
  funext x
  unfold W Wreal
  by_cases hx : x ∈ Icc (-V) V
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,Complex.ofReal_zero]

theorem W_even (V : ℝ) : Function.Even (Wreal V) := by
  intro x
  have he : -x ∈ Icc (-V) V ↔ x ∈ Icc (-V) V := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  unfold Wreal
  by_cases hx : x ∈ Icc (-V) V
  · rw [indicator_of_mem (he.mpr hx),indicator_of_mem hx,abs_neg]
  · rw [indicator_of_notMem (fun hn => hx (he.mp hn)),indicator_of_notMem hx]

theorem W_support (V : ℝ) : ∀ u > V, Wreal V u = 0 := by
  intro u hu
  exact indicator_of_notMem (fun h : u ∈ Icc (-V) V => hu.not_ge h.2) _

theorem Wreal_zero (V : ℝ) (hv : 0 < V) : Wreal V 0 = 1 := by
  unfold Wreal
  rw [indicator_of_mem (show (0:ℝ) ∈ Icc (-V) V from ⟨by linarith,hv.le⟩)]
  simp [W0]

theorem W_cont (V : ℝ) (hv : 0 < V) : Continuous (Wreal V) := by
  unfold Wreal
  apply continuous_indicator
  · intro u hu
    rw [frontier_Icc (by linarith : -V ≤ V)] at hu
    simp at hu
    have hV : W0 V V = 0 := by simpa [g] using g_V hv 0
    rcases hu with rfl | rfl
    · simpa [abs_of_pos hv] using hV
    · simpa [abs_of_pos hv] using hV
  · unfold W0
    fun_prop

theorem test_integrable (a τ V : ℝ) (hv : 0 < V) :
    Integrable (test a τ (Wreal V)) := by
  let F := fun x : ℝ => Complex.exp (↑(a*|x|)+(↑(τ*x):ℂ)*Complex.I)*(W0 V |x|:ℂ)
  have h : test a τ (Wreal V) = (Icc (-V) V).indicator F := by
    funext x
    unfold test Wreal
    by_cases hx : x ∈ Icc (-V) V
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,Complex.ofReal_zero,mul_zero]
  rw [h]
  have hF : Continuous F := by unfold F W0; fun_prop
  exact hF.integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem actual_K_eq (a τ V : ℝ) :
    K a τ (Wreal V) = GBLinnikWeilWeightedRow.kernel a τ (W V) := by rw [K_eq,W_cast]

theorem test_fourier_integrable (a τ V : ℝ) (hv : 0 < V) :
    Integrable (𝓕 (test a τ (Wreal V))) := by
  have hi : Integrable (K a τ (Wreal V)) := by
    rw [actual_K_eq]
    exact shifted_integrable a V τ hv
  let F := 𝓕 (test a τ (Wreal V))
  have hc : (2*π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  apply (integrable_comp_mul_left_iff F hc).1
  convert hi using 1
  ext t
  change F ((2*π)⁻¹*t) = F (t/(2*π))
  rw [div_eq_mul_inv,mul_comm]

theorem actual_K_log (a τ V σ c : ℝ) (hv : 0 < V) (hc : 0 < c) :
    Integrable (fun t => ‖K a τ (Wreal V) t‖ * B σ c t) := by
  simp_rw [actual_K_eq]
  exact shifted_log_integrable a V τ σ c hv hc

/-- Actual nonprincipal Weil–Cosine formula with no test-function side assumptions. -/
theorem nonprincipal_cosine_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (τ V : ℝ) (hv : 0 < V) :
    (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val : ℂ) *
      𝓕 (W V) ((r.val.im-τ)/(2*π))) =
      (Real.log ((q:ℝ)/π):ℂ) +
      ((1/(2*π):ℝ):ℂ) *
        (∫ t, K 0 τ (Wreal V) t * ((digamma (z (1/2+parity χ) t)).re:ℂ)) -
      ((1/π:ℝ):ℂ) * ((finitePenalty χ τ V (Wreal V)).re:ℂ) := by
  have hI : Integrable (fun u => (rexp (2*|u|):ℂ)*(Wreal V u:ℂ)) := by
    have h (u : ℝ) : (Wreal V u:ℂ) = W V u := congrFun (W_cast V) u
    simp_rw [h]
    exact amplified_integrable 2 V
  have h := nonprincipal_formula χ hχ hp hGRH τ V (Wreal V) (W_even V) (W_cont V hv)
    (W_support V) hI (fun a _ => test_integrable a τ V hv)
    (fun a _ => test_fourier_integrable a τ V hv) (actual_K_log 2 τ V 2 1 hv (by norm_num))
    (actual_K_log 2 τ V (5/2+parity χ) (1/4) hv (by norm_num))
    (actual_K_log 0 τ V (1/2+parity χ) (1/4) hv (by norm_num))
  simpa only [W_cast,Wreal_zero V hv,mul_one] using h

#print axioms nonprincipal_cosine_formula
end
end GBLinnikWeilActualDecay
