import GBLinnikWeilDigammaBound
import GBLinnikMinorPoissonGamma

open MeasureTheory Filter
open scoped FourierTransform Convolution Topology
noncomputable section
namespace GBLinnikWeilDigammaPair
open GBLinnikWeilDigammaBound GBLinnikMinorPoisson

def z (σ t : ℝ) : ℂ := (σ/2:ℝ)+(t/2:ℝ)*Complex.I
def B (σ c t : ℝ) : ℝ :=
  (1+c⁻¹)*(1+Real.log (|σ/2-1|+|t|/2+2)) + c⁻¹
def partialD (σ : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ↑(∑ n ∈ Finset.range N, (coeff (z σ t) n).re)
def total (σ t : ℝ) : ℂ := ↑((∑' n, coeff (z σ t) n).re)

lemma z_re (σ t : ℝ) : (z σ t).re = σ/2 := by simp [z]

lemma partial_continuous (σ : ℝ) (hσ : 0 < σ) (N : ℕ) : Continuous (partialD σ N) := by
  unfold partialD
  apply Complex.continuous_ofReal.comp
  apply continuous_finsetSum _
  intro n hn
  apply Complex.continuous_re.comp
  unfold coeff
  refine continuous_const.sub (Continuous.inv₀ ?_ ?_)
  · unfold z
    fun_prop
  · intro t ht
    have hre := congrArg Complex.re ht
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re, z_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

lemma partial_norm (σ c t : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (hσ : c ≤ σ/2) (N : ℕ) :
    ‖partialD σ N t‖ ≤ B σ c t := by
  unfold partialD
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (partial_sum_vertical_bound σ t hc hc' hσ N)
  apply Finset.sum_le_sum
  intro n hn
  exact Complex.abs_re_le_norm _

lemma partial_tendsto (σ : ℝ) (hσ : 0 < σ) (t : ℝ) :
    Tendsto (fun N => partialD σ N t) atTop (𝓝 (total σ t)) := by
  have h : Summable (fun n => coeff (z σ t) n) := summable_norm_iff.mp
    (summable_coeff_norm _ (by rw [z_re]; positivity))
  have ht := (Complex.continuous_re.tendsto _).comp h.hasSum.tendsto_sum_nat
  unfold partialD total
  have h' := (Complex.continuous_ofReal.tendsto _).comp ht
  simpa only [Function.comp_def, Complex.re_sum] using h'

lemma integral_partial_tendsto (σ c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (hσ : c ≤ σ/2)
    (J : ℝ → ℂ) (hJ : AEStronglyMeasurable J)
    (hlog : Integrable (fun t => ‖J t‖ * B σ c t)) :
    Tendsto (fun N => ∫ t, J t * partialD σ N t) atTop (𝓝 (∫ t, J t * total σ t)) := by
  have hσ' : 0 < σ := by linarith
  refine tendsto_integral_of_dominated_convergence (fun t => ‖J t‖ * B σ c t)
    (fun N => hJ.mul (partial_continuous σ hσ' N).aestronglyMeasurable) hlog ?_ ?_
  · intro N
    exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (partial_norm σ c t hc hc' hσ N) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun t =>
      (tendsto_const_nhds (x := J t)).mul (partial_tendsto σ hσ' t)

lemma coeff_re_poisson (σ t : ℝ) (n : ℕ) (hσ : 0 < σ) :
    ((coeff (z σ t) n).re : ℂ) =
      ((n:ℂ)+1)⁻¹ - (2*Real.pi:ℝ)*poisson (2*n+σ) t := by
  unfold coeff poisson
  rw [Complex.sub_re, Complex.ofReal_sub]
  congr 1
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  · rw [Complex.inv_re]
    have hre : ((n:ℂ)+z σ t).re = (n:ℝ)+σ/2 := by simp [z_re]
    have him : ((n:ℂ)+z σ t).im = t/2 := by simp [z]
    have hb : 0 < (2*(n:ℝ)+σ) := by positivity
    have hden : 0 < ((n:ℝ)+σ/2)^2+(t/2)^2 := by positivity
    rw [Complex.normSq_apply, hre, him, ← Complex.ofReal_mul]
    norm_cast
    push_cast
    field_simp [Real.pi_ne_zero, hb.ne', hden.ne']


lemma single_coeff_pair (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) (J H : ℝ → ℂ)
    (hJ : Integrable J) (hH : Integrable H)
    (hconv : (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) = H)
    (hmass : (∫ t, J t) = ∫ t, H t) (n : ℕ) :
    (∫ t, J t * ((coeff (z (a+σ) t) n).re : ℂ)) =
      ∫ t, H t * ((coeff (z σ t) n).re : ℂ) := by
  let k : ℂ := ((n:ℂ)+1)⁻¹
  let d : ℂ := (2*Real.pi:ℝ)
  let b : ℝ := 2*n+σ
  have hb : 0 < b := by unfold b; positivity
  have hp := semigroup_pairing a b ha hb J hJ
  rw [hconv] at hp
  have hPB (r : ℝ) (hr : 0 < r) (G : ℝ → ℂ) (hG : Integrable G) :
      Integrable (fun t => (G t * poisson r t) * d) := by
    apply Integrable.mul_const
    refine (hG.norm.const_mul (1/(Real.pi*r))).mono ?_ ?_
    · refine hG.aestronglyMeasurable.mul ?_
      have h : Continuous (poisson r) := by
        unfold poisson
        apply Complex.continuous_ofReal.comp
        apply continuous_const.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
        intro t
        exact (show 0 < Real.pi*(r^2+t^2) by positivity).ne'
      exact h.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_comm (1/(Real.pi*r))]
        exact mul_le_mul_of_nonneg_left (poisson_norm_le r t hr) (norm_nonneg _)
  have hRe (r : ℝ) (hr : 0 < r) (G : ℝ → ℂ) (hG : Integrable G) :
      (∫ t, G t * ((coeff (z r t) n).re : ℂ)) =
        (∫ t, G t) * k - (∫ t, G t * poisson (2*n+r) t)*d := by
    simp_rw [coeff_re_poisson r _ n hr, mul_sub]
    change (∫ t, G t*k - G t*(d*poisson (2*n+r) t)) = _
    have hh (t : ℝ) : G t*(d*poisson (2*n+r) t) = (G t*poisson (2*n+r) t)*d := by ring
    simp_rw [hh]
    rw [integral_sub (hG.mul_const k) (hPB _ (by positivity) G hG)]
    rw [integral_mul_const, integral_mul_const]
  rw [hRe _ (by positivity) J hJ, hRe _ hσ H hH, hmass]
  have he : 2*(n:ℝ)+(a+σ) = a+b := by unfold b; ring
  rw [he, hp]

lemma partial_pair (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) (J H : ℝ → ℂ)
    (hJ : Integrable J) (hH : Integrable H)
    (hconv : (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) = H)
    (hmass : (∫ t, J t) = ∫ t, H t)
    (hJi : ∀ n : ℕ, Integrable (fun t => J t * ((coeff (z (a+σ) t) n).re : ℂ)))
    (hHi : ∀ n : ℕ, Integrable (fun t => H t * ((coeff (z σ t) n).re : ℂ)))
    (N : ℕ) :
    (∫ t, J t * partialD (a+σ) N t) = ∫ t, H t * partialD σ N t := by
  simp only [partialD, Complex.ofReal_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun n _ => hJi n), integral_finsetSum _ (fun n _ => hHi n)]
  congr 1
  funext n
  exact single_coeff_pair a σ ha hσ J H hJ hH hconv hmass n

lemma digamma_coeff_series_pair (a σ c : ℝ) (ha : 0 < a) (hc : 0 < c) (hc' : c ≤ 1)
    (hσ : c ≤ σ/2) (J H : ℝ → ℂ)
    (hJ : Integrable J) (hH : Integrable H)
    (hconv : (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) = H)
    (hmass : (∫ t, J t) = ∫ t, H t)
    (hJi : ∀ n : ℕ, Integrable (fun t => J t * ((coeff (z (a+σ) t) n).re : ℂ)))
    (hHi : ∀ n : ℕ, Integrable (fun t => H t * ((coeff (z σ t) n).re : ℂ)))
    (hJlog : Integrable (fun t => ‖J t‖ * B (a+σ) c t))
    (hHlog : Integrable (fun t => ‖H t‖ * B σ c t)) :
    (∫ t, J t * total (a+σ) t) = ∫ t, H t * total σ t := by
  have hσ' : 0 < σ := by linarith
  have h₁ := integral_partial_tendsto (a+σ) c hc hc' (by linarith)
    J hJ.aestronglyMeasurable hJlog
  have h₂ := integral_partial_tendsto σ c hc hc' hσ H hH.aestronglyMeasurable hHlog
  exact tendsto_nhds_unique h₁ (by
    simpa only [partial_pair a σ ha hσ' J H hJ hH hconv hmass hJi hHi] using h₂)

#print axioms digamma_coeff_series_pair
#print axioms coeff_re_poisson
#print axioms integral_partial_tendsto
end GBLinnikWeilDigammaPair
