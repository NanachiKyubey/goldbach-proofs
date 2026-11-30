import GBLinnikWeilRowL1
import GBLinnikWeilEulerL1

open Complex MeasureTheory
open scoped FourierTransform Convolution Topology
namespace GBLinnikWeilFormula
open GBLinnikWeilPrimeBridge GBLinnikWeilPrincipalPole GBLinnikWeilDirichletPrime
open GBLinnikWeilEulerL1 GBLinnikWeilWeightedRow GBLinnikWeilDecompAssembly
open GBLinnikWeilDigammaPair GBLinnikWeilDigammaActual GBLinnikWeilRowL1
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMinorPoisson
noncomputable section

def K (a τ : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℂ := J (test a τ W) t

lemma K_eq (a τ : ℝ) (W : ℝ → ℝ) : K a τ W = kernel a τ (fun u => (W u:ℂ)) :=
  funext fun t => angular_test_eq a τ t W

lemma test_cont (a τ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    Continuous (test a τ W) := by
  unfold test
  fun_prop

lemma K_conv (τ : ℝ) (W : ℝ → ℝ)
    (hI : Integrable (fun u => (Real.exp (2*|u|):ℂ)*(W u:ℂ))) :
    (poisson 2 ⋆[ContinuousLinearMap.mul ℂ ℂ] K 2 τ W) = K 0 τ W := by
  rw [K_eq, K_eq]
  ext1 t
  have h := angular_cancel_shift 2 τ t (by norm_num) (fun u => (W u:ℂ)) hI
  exact h.trans (by unfold kernel; simp)

def finitePenalty {q : ℕ} (χ : DirichletCharacter ℂ q) (τ V : ℝ) (W : ℝ → ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌊Real.exp V⌋₊, (2*Real.pi:ℝ) •
    (c χ n * e (Real.log (n+1)) τ * W (Real.log (n+1)) *
      Real.exp (-Real.log (n+1)/2))

theorem nonprincipal_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (τ V : ℝ) (W : ℝ → ℝ) (hW : Function.Even W) (hC : Continuous W)
    (hV : ∀ u > V, W u = 0)
    (hI : Integrable (fun u => (Real.exp (2*|u|):ℂ)*(W u:ℂ)))
    (hTf : ∀ a ∈ ({0,2} : Set ℝ), Integrable (test a τ W))
    (hF : ∀ a ∈ ({0,2} : Set ℝ), Integrable (𝓕 (test a τ W)))
    (hJ2 : Integrable (fun t => ‖K 2 τ W t‖ * B 2 1 t))
    (hJlog : Integrable (fun t => ‖K 2 τ W t‖ * B (5/2+parity χ) (1/4) t))
    (hHlog : Integrable (fun t => ‖K 0 τ W t‖ * B (1/2+parity χ) (1/4) t)) :
    (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val : ℂ) *
      𝓕 (fun u => (W u:ℂ)) ((r.val.im-τ)/(2*Real.pi))) =
    ((Real.log ((q:ℝ)/Real.pi) * W 0 : ℝ) : ℂ) +
      ((1/(2*Real.pi):ℝ):ℂ) *
        (∫ t, K 0 τ W t * ((digamma (z (1/2+parity χ) t)).re:ℂ)) -
      ((1/Real.pi:ℝ):ℂ) * ((finitePenalty χ τ V W).re:ℂ) := by
  have h0 : (0:ℝ) ∈ ({0,2} : Set ℝ) := by simp
  have h2 : (2:ℝ) ∈ ({0,2} : Set ℝ) := by simp
  let J0 := K 2 τ W
  let H0 := K 0 τ W
  let p := parity χ
  have hp0 : 0 ≤ p := by unfold p parity; split_ifs <;> norm_num
  have hJI : Integrable J0 := integrable_J _ (hF 2 h2)
  have hHI : Integrable H0 := integrable_J _ (hF 0 h0)
  have hProd := row_product χ hχ hp hGRH J0 hJI hJ2
  have hK : J0 = kernel 2 τ (fun u => (W u:ℂ)) := K_eq _ _ _
  rw [hK] at hProd
  rw [actual_zero_pair χ hχ hp hGRH τ (fun u => (W u:ℂ)) hI
    (hK ▸ hJI.aestronglyMeasurable) hProd, ← hK]
  let D (t : ℝ) : ℂ := ((digamma (z (5/2+p) t)).re:ℂ)
  let A : ℂ := (1/(2*Real.pi):ℝ)
  let P : ℂ := (1/Real.pi:ℝ)
  let Q : ℂ := (Real.log ((q:ℝ)/Real.pi):ℝ)
  have hδ (t : ℝ) :
      J0 t * ↑((logDeriv (completion χ) (point (5/2) t)).re/Real.pi) =
        J0 t*(A*Q) + (J0 t*D t)*A + (J0 t*((E χ t).re:ℂ))*P := by
    rw [re_logDeriv_point χ hχ _ _ (by norm_num)]
    unfold D A P Q p E point s
    push_cast
    ring
  simp_rw [hδ]
  have hc : (1/4:ℝ) ≤ (1/2+p)/2 := by linarith
  have hc' : (1/4:ℝ) ≤ (5/2+p)/2 := by linarith
  have hGD := actual_integrable (5/2+p) (1/4) (by norm_num) (by norm_num) hc' J0 hJI hJlog
  have hED := re_E_integrable χ hχ J0 hJI
  have h1 : Integrable (fun t => J0 t * (A*Q)) := hJI.mul_const _
  have h2' : Integrable (fun t => (J0 t*D t)*A) := hGD.mul_const _
  have h3 : Integrable (fun t => (J0 t*((E χ t).re:ℂ))*P) := hED.mul_const _
  have hsplit :
      (∫ t, J0 t*(A*Q) + (J0 t*D t)*A + (J0 t*((E χ t).re:ℂ))*P) =
        (∫ t, J0 t*(A*Q)) + (∫ t, (J0 t*D t)*A) + (∫ t, (J0 t*((E χ t).re:ℂ))*P) := by
    simpa only [Pi.add_apply, integral_add h1 h2'] using integral_add (h1.add h2') h3
  rw [hsplit, integral_mul_const, integral_mul_const, integral_mul_const]
  have hm := equal_test_mass 2 τ W (test_cont _ _ _ hC) (hTf 2 h2) (hF 2 h2)
    (test_cont _ _ _ hC) (hTf 0 h0) (hF 0 h0)
  have hg := actual_digamma_pair 2 (1/2+p) (1/4) (by norm_num) (by norm_num)
    (by norm_num) hc J0 H0 hJI hHI (K_conv τ W hI) hm
    (by rw [show (2+(1/2+p):ℝ) = 5/2+p by ring]; exact hJlog) hHlog
  have hG : (∫ t, J0 t*D t) = ∫ t, H0 t*((digamma (z (1/2+p) t)).re:ℂ) := by
    have he : (2+(1/2+p):ℝ) = 5/2+p := by ring
    rw [he] at hg
    exact hg
  rw [hG, integral_re_E χ hχ J0 hJI (fun t => J_real _ _ _ _ hW)]
  have hpen := pair_actual_euler χ 2 τ (5/2) V (by norm_num) W hW
    (test_cont _ _ _ hC) (hTf 2 h2) (hF 2 h2) (by norm_num) hV
  have he : (∫ t, J0 t * E χ t) = -(finitePenalty χ τ V W) := by
    rw [← neg_eq_iff_eq_neg, ← integral_neg]
    simpa only [J0, K, E, logDeriv_apply, mul_neg, neg_div, finitePenalty] using hpen
  have hM : (∫ t, J0 t) = (2*Real.pi:ℝ) • (W 0:ℂ) := by
    simpa [J0, K, test] using mass (test 2 τ W) (test_cont _ _ _ hC) (hTf 2 h2) (hF 2 h2)
  rw [he, hM]
  unfold A P Q H0 p
  simp only [Algebra.smul_def, Complex.coe_algebraMap, Complex.neg_re,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  have hn : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hn] <;> ring

#print axioms nonprincipal_formula
end
end GBLinnikWeilFormula
