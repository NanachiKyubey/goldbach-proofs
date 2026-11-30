import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
open Real Complex MeasureTheory
open scoped FourierTransform RealInnerProductSpace BigOperators
namespace GBLinnikWeilPrimeBridge

def e (u t : ℝ) : ℂ := Complex.exp ((↑(-(t * u)) : ℂ) * Complex.I)
def J (f : ℝ → ℂ) (t : ℝ) : ℂ := 𝓕 f (t / (2 * Real.pi))

lemma norm_e (u t : ℝ) : ‖e u t‖ = 1 := by simp [e, Complex.norm_exp]

lemma inversion (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕 f)) (u : ℝ) :
    (∫ t : ℝ, J f t * e u t) = (2 * Real.pi : ℝ) • f (-u) := by
  let g : ℝ → ℂ := fun x => Complex.exp (↑(2 * Real.pi * ⟪x, -u⟫) * Complex.I) * 𝓕 f x
  have hg : (∫ x, g x) = f (-u) := by
    rw [← hi.fourierInv_fourier_eq hF hf.continuousAt, Real.fourierInv_eq']
    rfl
  calc
    (∫ t : ℝ, J f t * e u t) = ∫ t : ℝ, g (t / (2 * Real.pi)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [g, J, e, Real.inner_apply, mul_neg]
      rw [mul_comm (𝓕 f _)]
      congr 3
      field_simp [Real.pi_ne_zero]
    _ = (2 * Real.pi : ℝ) • f (-u) := by
      rw [Measure.integral_comp_div, hg, abs_of_pos (by positivity)]

lemma integral_e_mul (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕 f)) (c : ℂ) (u : ℝ) :
    (∫ t : ℝ, J f t * (c * e u t)) = c * ((2 * Real.pi : ℝ) • f (-u)) := by
  simp_rw [← mul_assoc, mul_comm (J f _) c, mul_assoc]
  rw [integral_const_mul, inversion f hf hi hF]

def test (a τ : ℝ) (W : ℝ → ℝ) (u : ℝ) : ℂ :=
  Complex.exp (↑(a * |u|) + (↑(τ * u) : ℂ) * Complex.I) * W u

lemma test_neg (a τ u : ℝ) (W : ℝ → ℝ) (hW : Function.Even W) :
    test a τ W (-u) = (Real.exp (a * |u|) : ℂ) * e u τ * W u := by
  simp [test, e, hW u, Complex.exp_add, Complex.ofReal_exp]

lemma euler_term (a τ σ u : ℝ) (W : ℝ → ℝ) (hW : Function.Even W)
    (hf : Continuous (test a τ W)) (hi : Integrable (test a τ W))
    (hF : Integrable (𝓕 (test a τ W))) (hu : 0 ≤ u) (ha : a = σ - 1/2)
    (c : ℂ) :
    (∫ t : ℝ, J (test a τ W) t * ((c * Real.exp (-σ * u)) * e u t)) =
      (2 * Real.pi : ℝ) • (c * e u τ * W u * Real.exp (-u / 2)) := by
  rw [integral_e_mul _ hf hi hF, test_neg _ _ _ _ hW, abs_of_nonneg hu]
  have he : (↑(Real.exp (-σ * u)) : ℂ) * ↑(Real.exp (a * u)) =
      ↑(Real.exp (-u / 2)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    rw [ha]
    ring
  simp only [Algebra.smul_def, Complex.coe_algebraMap]
  calc
    _ = (↑(2 * Real.pi) : ℂ) * (c * e u τ * W u) *
        ((↑(Real.exp (-σ * u)) : ℂ) * ↑(Real.exp (a * u))) := by ring
    _ = _ := by rw [he]; ring

lemma integrable_J (f : ℝ → ℂ) (hF : Integrable (𝓕 f)) : Integrable (J f) := by
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h := (integrable_comp_mul_left_iff (𝓕 f) hc).2 hF
  convert h using 1
  ext t
  unfold J
  rw [div_eq_mul_inv, mul_comm]

lemma pair_euler_series {ι : Type*} [Countable ι] (a τ σ : ℝ) (W : ℝ → ℝ)
    (hW : Function.Even W) (hf : Continuous (test a τ W)) (hi : Integrable (test a τ W))
    (hF : Integrable (𝓕 (test a τ W))) (ha : a = σ - 1/2)
    (u : ι → ℝ) (hu : ∀ n, 0 ≤ u n) (c : ι → ℂ)
    (hS : Summable (fun n => ‖c n‖ * Real.exp (-σ * u n))) :
    (∫ t : ℝ, ∑' n, J (test a τ W) t * ((c n * Real.exp (-σ * u n)) * e (u n) t)) =
      ∑' n, (2 * Real.pi : ℝ) • (c n * e (u n) τ * W (u n) * Real.exp (-u n / 2)) := by
  let F : ι → ℝ → ℂ := fun n t => J (test a τ W) t * ((c n * Real.exp (-σ * u n)) * e (u n) t)
  have hJ := integrable_J _ hF
  have hn (n : ι) (t : ℝ) : ‖F n t‖ =
      (‖c n‖ * Real.exp (-σ * u n)) * ‖J (test a τ W) t‖ := by
    simp only [F, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_comm _ _
  have hfi (n : ι) : Integrable (F n) := by
    rw [← integrable_norm_iff]
    · simpa only [hn] using hJ.norm.const_mul (‖c n‖ * Real.exp (-σ * u n))
    · apply hJ.aestronglyMeasurable.mul
      exact (continuous_const.mul (by unfold e; fun_prop : Continuous (e (u n)))).aestronglyMeasurable
  have hfs : Summable (fun n => ∫ t, ‖F n t‖) := by
    simp_rw [hn, integral_const_mul]
    exact hS.mul_right _
  change (∫ t : ℝ, ∑' n, F n t) = _
  rw [← integral_tsum_of_summable_integral_norm hfi hfs]
  congr 1
  funext n
  exact euler_term a τ σ (u n) W hW hf hi hF (hu n) ha (c n)

lemma pair_euler_finite {ι : Type*} [Countable ι] (a τ σ : ℝ) (W : ℝ → ℝ)
    (hW : Function.Even W) (hf : Continuous (test a τ W)) (hi : Integrable (test a τ W))
    (hF : Integrable (𝓕 (test a τ W))) (ha : a = σ - 1/2)
    (u : ι → ℝ) (hu : ∀ n, 0 ≤ u n) (c : ι → ℂ)
    (hS : Summable (fun n => ‖c n‖ * Real.exp (-σ * u n)))
    (s : Finset ι) (hs : ∀ n ∉ s, W (u n) = 0) :
    (∫ t : ℝ, ∑' n, J (test a τ W) t * ((c n * Real.exp (-σ * u n)) * e (u n) t)) =
      ∑ n ∈ s, (2 * Real.pi : ℝ) • (c n * e (u n) τ * W (u n) * Real.exp (-u n / 2)) := by
  rw [pair_euler_series a τ σ W hW hf hi hF ha u hu c hS]
  exact tsum_eq_sum fun n hn => by simp [hs n hn]

lemma finite_log_penalty (a τ σ V : ℝ) (W : ℝ → ℝ)
    (hW : Function.Even W) (hf : Continuous (test a τ W)) (hi : Integrable (test a τ W))
    (hF : Integrable (𝓕 (test a τ W))) (ha : a = σ - 1/2)
    (hV : ∀ u > V, W u = 0) (c : ℕ → ℂ)
    (hS : Summable (fun n : ℕ => ‖c n‖ * Real.exp (-σ * Real.log (n+1)))) :
    (∫ t : ℝ, ∑' n : ℕ, J (test a τ W) t *
          ((c n * Real.exp (-σ * Real.log (n+1))) * e (Real.log (n+1)) t)) =
      ∑ n ∈ Finset.range ⌊Real.exp V⌋₊, (2 * Real.pi : ℝ) •
        (c n * e (Real.log (n+1)) τ * W (Real.log (n+1)) * Real.exp (-Real.log (n+1) / 2)) := by
  refine pair_euler_finite a τ σ W hW hf hi hF ha (fun n : ℕ => Real.log (n+1)) ?_ c hS _ ?_
  · intro n
    apply Real.log_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n hn
    apply hV
    have hm : ⌊Real.exp V⌋₊ ≤ n := Nat.le_of_not_gt (by simpa using hn)
    have hp : Real.exp V < ((n+1 : ℕ) : ℝ) :=
      Nat.lt_of_floor_lt (Nat.lt_succ_of_le hm)
    have h' := Real.strictMonoOn_log (Set.mem_Ioi.mpr (Real.exp_pos V))
      (Set.mem_Ioi.mpr (by positivity : 0 < ((n+1 : ℕ) : ℝ))) hp
    simpa [Real.log_exp, Nat.cast_add, Nat.cast_one] using h'

lemma mass (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕 f)) :
    (∫ t, J f t) = (2*Real.pi:ℝ) • f 0 := by
  simpa [e] using inversion f hf hi hF 0

lemma equal_test_mass (a τ : ℝ) (W : ℝ → ℝ)
    (hJc : Continuous (test a τ W)) (hHi : Integrable (test a τ W))
    (hJF : Integrable (𝓕 (test a τ W)))
    (hHc : Continuous (test 0 τ W)) (hJi : Integrable (test 0 τ W))
    (hHF : Integrable (𝓕 (test 0 τ W))) :
    (∫ t, J (test a τ W) t) = ∫ t, J (test 0 τ W) t := by
  rw [mass _ hJc hHi hJF, mass _ hHc hJi hHF]
  simp [test]

#print axioms equal_test_mass
#print axioms finite_log_penalty

end GBLinnikWeilPrimeBridge
