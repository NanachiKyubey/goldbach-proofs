import GBLinnikMinorWeilFourier
import GBLinnikWeilPrimePenaltyBound
import GBLinnikWeilDigammaParity

open MeasureTheory Set
open scoped FourierTransform
namespace GBLinnikWeilActualArchimedean
open Real GBLinnikWeilActualDecay GBLinnikWeilFormula
open GBLinnikMinorWeilCos GBLinnikWeilPrimeBridge GBLinnikWeilPrimePenaltyBound
open GBLinnikWeilDecompAssembly GBLinnikWeilDigammaPair
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
noncomputable section

theorem W_eq_corrWidth (V : ℝ) (hv : 0 < V) : W V = corrWidth V := by
  funext x
  unfold W corrWidth corrC
  rw [corr_formula]
  have ha : |V⁻¹*x| = |x|/V := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le),div_eq_mul_inv,mul_comm]
  rw [ha]
  by_cases hx : x ∈ Icc (-V) V
  · rw [indicator_of_mem hx, ite_eq_left ((div_le_one hv).mpr (abs_le.mpr hx))]
    have h : π*(|x|/V) = b V*|x| := by unfold b; ring
    rw [h]
    rfl
  · have h' : ¬ |x|/V ≤ 1 := fun h => hx (abs_le.mp ((div_le_one hv).mp h))
    rw [indicator_of_notMem hx,ite_eq_right h',Complex.ofReal_zero]

theorem K0_eq (V τ t : ℝ) (hv : 0 < V) :
    K 0 τ (Wreal V) t = (weilHatWidth V (t-τ) : ℂ) := by
  rw [actual_K_eq,GBLinnikWeilWeightedRow.kernel]
  simp only [zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [W_eq_corrWidth V hv]
  exact corr_width_fourier V (t-τ) hv

theorem hatWidth_nonneg (V r : ℝ) (hv : 0 < V) : 0 ≤ weilHatWidth V r := by
  unfold weilHatWidth weilHat
  positivity

def η (V τ t : ℝ) : ℝ := weilHatWidth V (t-τ)/(2*π)

theorem eta_nonneg (V τ t : ℝ) (hv : 0 < V) : 0 ≤ η V τ t :=
  div_nonneg (hatWidth_nonneg V _ hv) (by positivity)

theorem eta_integrable (V τ : ℝ) (hv : 0 < V) : Integrable (η V τ) := by
  have h := (shifted_integrable 0 V τ hv).norm
  have he : (fun t => ‖GBLinnikWeilWeightedRow.kernel 0 τ (W V) t‖) =
      (fun t => weilHatWidth V (t-τ)) := by
    funext t
    rw [← congrFun (actual_K_eq 0 τ V) t,K0_eq V τ t hv,Complex.norm_real,
      Real.norm_of_nonneg (hatWidth_nonneg V _ hv)]
  rw [he] at h
  exact h.div_const _

theorem eta_mass (V τ : ℝ) (hv : 0 < V) : (∫ t, η V τ t) = 1 := by
  have h := GBLinnikWeilPrimeBridge.inversion (test 0 τ (Wreal V))
    (test_cont 0 τ (Wreal V) (W_cont V hv))
    (test_integrable 0 τ V hv) (test_fourier_integrable 0 τ V hv) 0
  have h' : (∫ t, K 0 τ (Wreal V) t) = (2*π:ℝ) • (1:ℂ) := by
    simpa [K, e, test, Wreal_zero V hv] using h
  simp_rw [K0_eq V τ _ hv] at h'
  rw [integral_complex_ofReal,Complex.real_smul,mul_one] at h'
  have h'' : (∫ t, weilHatWidth V (t-τ)) = 2*π := Complex.ofReal_inj.mp h'
  unfold η
  rw [integral_div,h'']
  exact div_self (by positivity)

def L (t : ℝ) : ℝ := Real.log (t^2+9/4)/2

theorem actual_log_integrable (V τ : ℝ) (hv : 0 < V) :
    Integrable (fun t => η V τ t * L t) := by
  have hl (t : ℝ) : 0 ≤ L t := by
    unfold L
    exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg t])) (by norm_num)
  have hu (t : ℝ) : L t ≤ B 2 1 t := by
    have hpos : 0 < |t|/2+2 := by positivity
    have hX : t^2+(9/4:ℝ) ≤ (2*(|t|/2+2))^2 := by
      rw [← sq_abs t]
      nlinarith [abs_nonneg t]
    have h := Real.log_le_log (by positivity) hX
    rw [Real.log_pow,Real.log_mul (by norm_num) hpos.ne'] at h
    have hlog : 0 ≤ Real.log (|t|/2+2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    unfold L B
    norm_num at *
    linarith only [h,hlog,h2]
  have hi := (actual_K_log 0 τ V 2 1 hv (by norm_num)).div_const (2*π)
  apply hi.mono'
  · apply Continuous.aestronglyMeasurable
    have h : Continuous (η V τ) := by
      have he : η V τ = fun t => (K 0 τ (Wreal V) t).re / (2*π) := by
        funext t
        rw [K0_eq V τ t hv]
        rfl
      rw [he,actual_K_eq]
      exact (Complex.continuous_re.comp (kernel_continuous 0 V τ)).div_const _
    apply h.mul
    unfold L
    fun_prop (disch := intro t; positivity)
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_of_nonneg (mul_nonneg (eta_nonneg V τ t hv) (hl t))]
    change η V τ t * L t ≤ (‖K 0 τ (Wreal V) t‖*B 2 1 t)/(2*π)
    rw [K0_eq V τ t hv,Complex.norm_real,Real.norm_of_nonneg (hatWidth_nonneg V _ hv)]
    unfold η
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left (hu t)
      (div_nonneg (hatWidth_nonneg V (t-τ) hv) (show 0 ≤ 2*π from by positivity))

theorem zero_sum_raw_log_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (V τ : ℝ) (hv : 0 < V) :
    (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val : ℂ) *
      𝓕 (W V) ((r.val.im-τ)/(2*π))).re ≤
      Real.log ((q:ℝ)/(2*π)) + P V + ∫ t, η V τ t * L t := by
  let σ := 1/2+parity χ
  let H := K 0 τ (Wreal V)
  let G : ℝ → ℝ := fun t => (Complex.digamma (z σ t)).re
  have hpar : parity χ = 0 ∨ parity χ = 1 := by unfold parity; split_ifs <;> simp
  have hσ : (1/4:ℝ) ≤ σ/2 := by rcases hpar with h | h <;> norm_num [σ,h]
  have hH : Integrable H := by
    unfold H
    rw [actual_K_eq]
    exact shifted_integrable 0 V τ hv
  have hi : Integrable (fun t => H t * (G t:ℂ)) :=
    GBLinnikWeilDigammaActual.actual_integrable σ (1/4) (by norm_num) (by norm_num) hσ
      H hH (actual_K_log 0 τ V σ (1/4) hv (by norm_num))
  have hηG : Integrable (fun t => η V τ t * G t) := by
    convert hi.re.div_const (2*π) using 1
    funext t
    unfold H η
    rw [K0_eq V τ t hv]
    change _ = (↑(weilHatWidth V (t-τ)) * (G t:ℂ)).re / (2*π)
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  have hηU : Integrable (fun t => η V τ t * (L t-Real.log 2)) := by
    simp_rw [mul_sub]
    exact (actual_log_integrable V τ hv).sub ((eta_integrable V τ hv).mul_const _)
  have hArch : (∫ t, η V τ t * G t) ≤ (∫ t, η V τ t * L t) - Real.log 2 := by
    have h := integral_mono hηG hηU (fun t =>
      mul_le_mul_of_nonneg_left (GBLinnikWeilDigammaSharp.parity_log_bound t (parity χ) hpar)
        (eta_nonneg V τ t hv))
    simp_rw [mul_sub] at h
    rw [integral_sub (actual_log_integrable V τ hv) ((eta_integrable V τ hv).mul_const _),
      integral_mul_const,eta_mass V τ hv,one_mul] at h
    exact h
  have hR := congrArg Complex.re (nonprincipal_cosine_formula χ hχ hp hGRH τ V hv)
  change _ = ((Real.log ((q:ℝ)/π):ℂ)+((1/(2*π):ℝ):ℂ)*(∫ t, H t*(G t:ℂ)) -
    ((1/π:ℝ):ℂ)*((finitePenalty χ τ V (Wreal V)).re:ℂ)).re at hR
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero] at hR
  have hA : (1/(2*π))*(∫ t, H t*(G t:ℂ)).re = ∫ t, η V τ t * G t := by
    change (1/(2*π))*RCLike.re (∫ t, H t*(G t:ℂ)) = _
    rw [← integral_re hi, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only [H,η]
    rw [K0_eq V τ t hv]
    change 1/(2*π) * (↑(weilHatWidth V (t-τ)) * (G t:ℂ)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [hA] at hR
  have hP := prime_penalty_le χ V τ hv
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hπ := pi_ne_zero
  have hLog : Real.log ((q:ℝ)/π) - Real.log 2 = Real.log ((q:ℝ)/(2*π)) := by
    rw [← Real.log_div (y := 2) (div_ne_zero hq.ne' hπ) (by norm_num)]
    rw [div_div, mul_comm π]
  have hP' : -(1/π)*(finitePenalty χ τ V (Wreal V)).re ≤ P V := by
    convert hP using 1
    ring
  linarith only [hR,hP',hArch,hLog]

#print axioms zero_sum_raw_log_bound
#print axioms eta_mass
#print axioms actual_log_integrable
end
end GBLinnikWeilActualArchimedean
