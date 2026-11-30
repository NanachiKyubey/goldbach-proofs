import GBLinnikWeilPrimeBridge
import GBLinnikMinorPoissonConvolution

noncomputable section
open Real Complex MeasureTheory
open scoped FourierTransform Convolution ComplexConjugate
namespace GBLinnikWeilPrincipalPole
open GBLinnikWeilPrimeBridge GBLinnikMinorPoisson

lemma single_pole (a b τ : ℝ) (hb : 0 < b) (W : ℝ → ℝ)
    (hi : Integrable (test a τ W)) :
    (∫ t : ℝ, poisson b t * J (test a τ W) t) =
      ∫ u : ℝ, (Real.exp ((a-b)*|u|) : ℂ) * Complex.exp (↑(τ*u)*Complex.I) * W u := by
  let f := test a τ W
  let K (t u : ℝ) : ℂ := poisson b t * (e u t * f u)
  have hp := poisson_integrable b hb
  have hC : Continuous (fun tu : ℝ × ℝ => e tu.2 tu.1) := by
    unfold e
    fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) :=
    hp.aestronglyMeasurable.comp_fst.mul (hC.aestronglyMeasurable.mul hi.aestronglyMeasurable.comp_snd)
  have hk : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine (hp.norm.mul_prod hi.norm).mono hm ?_
    apply Filter.Eventually.of_forall
    intro tu
    simp [Function.uncurry, K, f, norm_e]
  have hed (t u : ℝ) : phase (t/(2*Real.pi)) u = e u t := by
    unfold phase e
    congr 3
    field_simp [Real.pi_ne_zero]
  calc
    _ = ∫ t, ∫ u, K t u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change poisson b t * 𝓕 f (t/(2*Real.pi)) = ∫ u, K t u
      rw [fourier_as_integral, ← integral_const_mul]
      simp only [hed, K, f]
    _ = ∫ u, ∫ t, K t u := integral_integral_swap hk
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      have hsw (t : ℝ) : phase (u/(2*Real.pi)) t = e u t := by
        rw [hed, e, e, mul_comm t u]
      calc
        (∫ t, K t u) = 𝓕 (poisson b) (u/(2*Real.pi)) * f u := by
          rw [fourier_as_integral, ← integral_mul_const]
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro t
          change K t u = phase (u/(2*Real.pi)) t * poisson b t * f u
          rw [hsw]
          unfold K
          ring
        _ = _ := by
          rw [angular_fourier_poisson b u hb]
          unfold f test
          rw [Complex.exp_add, ← Complex.ofReal_exp]
          simp only [← mul_assoc]
          rw [← Complex.ofReal_mul, ← Real.exp_add, show -b*|u|+a*|u| = (a-b)*|u| by ring]

lemma angular_test_eq (a τ t : ℝ) (W : ℝ → ℝ) :
    J (test a τ W) t =
      𝓕 (fun u : ℝ => (Real.exp (a*|u|):ℂ)*(W u:ℂ)) ((t-τ)/(2*Real.pi)) := by
  unfold J
  rw [fourier_as_integral, fourier_as_integral]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  unfold phase test
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  have h (x : ℝ) : -2*Real.pi*(x/(2*Real.pi))*u = -x*u := by
    field_simp [Real.pi_ne_zero]
  rw [h, h]
  have he : Complex.exp ((↑(-t*u) : ℂ)*Complex.I) *
      Complex.exp ((↑(τ*u) : ℂ)*Complex.I) =
      Complex.exp ((↑(-(t-τ)*u) : ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← he]
  ring

/-- The two principal corrections of the entire xi completion, exactly
reduced to entire Fourier test evaluations at imaginary shifts ±1/2. -/
lemma principal_pair (σ τ : ℝ) (hσ : 1 < σ) (W : ℝ → ℝ)
    (hi : Integrable (test (σ-1/2) τ W)) :
    (∫ t : ℝ, poisson σ t * J (test (σ-1/2) τ W) t) +
      (∫ t : ℝ, poisson (σ-1) t * J (test (σ-1/2) τ W) t) =
    (∫ u : ℝ, (Real.exp (-|u|/2) : ℂ) * Complex.exp (↑(τ*u)*Complex.I) * W u) +
      (∫ u : ℝ, (Real.exp (|u|/2) : ℂ) * Complex.exp (↑(τ*u)*Complex.I) * W u) := by
  rw [single_pole _ _ _ (by linarith) _ hi, single_pole _ _ _ (by linarith) _ hi]
  rw [show (σ-1/2)-σ = (-1/2 : ℝ) by ring, show (σ-1/2)-(σ-1) = (1/2 : ℝ) by ring]
  have hm (u : ℝ) : (-1/2 : ℝ)*|u| = -|u|/2 := by ring
  have hp (u : ℝ) : (1/2 : ℝ)*|u| = |u|/2 := by ring
  simp_rw [hm, hp]

lemma J_real (a τ t : ℝ) (W : ℝ → ℝ) (hW : Function.Even W) :
    ((J (test a τ W) t).re : ℂ) = J (test a τ W) t := by
  let g : ℝ → ℂ := fun u => phase (t/(2*Real.pi)) u * test a τ W u
  have hJ : J (test a τ W) t = ∫ u, g u := by
    unfold J
    rw [fourier_as_integral]
  rw [hJ]
  have hg (u : ℝ) : conj (g u) = g (-u) := by
    unfold g phase test
    rw [map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, abs_neg, hW u]
    rw [show -2*Real.pi*(t/(2*Real.pi))*(-u) = -(-2*Real.pi*(t/(2*Real.pi))*u) by ring,
      mul_neg τ u, Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, neg_mul, mul_neg, mul_neg]
    simp only [neg_mul]
  have h : conj (∫ u, g u) = ∫ u, g u := by
    rw [← integral_conj]
    conv_lhs => arg 2; ext u; rw [hg]
    exact integral_neg_eq_self g volume
  exact Complex.conj_eq_iff_re.mp h

#print axioms J_real
#print axioms principal_pair
#print axioms angular_test_eq
end GBLinnikWeilPrincipalPole
