import GBLinnikMajorAnalyticWindowLimit
import Mathlib.Analysis.Complex.Exponential

open Real Complex MeasureTheory Finset
namespace GBLinnikMajorAnalyticSpectralSummability
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
  GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticAmplitudeDecay
  GBLinnikMajorAnalyticWindowFrozen GBLinnikMajorAnalyticWindowPacket
  GBLinnikMajorAnalyticCompletedZeros

/-- A single genuine width-two Hadamard row, at zero, implies absolute
summability for each exponentially suppressed ordinate family. -/
theorem exp_summable {ι : Type*} (γ : ι → ℝ)
    (hR : Summable (fun i => 4/(4+(γ i)^2))) {d : ℝ} (hd : 0 < d) :
    Summable (fun i => Real.exp (-d*|γ i|)) := by
  let M := 4+2/d^2
  apply Summable.of_nonneg_of_le (g := fun i => Real.exp (-d*|γ i|))
    (f := fun i => (M/4)*(4/(4+(γ i)^2))) (fun _ => Real.exp_nonneg _) _ (hR.mul_left _)
  intro i
  have hp : 0 ≤ d*|γ i| := by positivity
  have hpoly : (d*|γ i|)^2 / 2 ≤ Real.exp (d*|γ i|) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (d*|γ i|) hp 2
  have hD : 0 < d^2 := by positivity
  have hS : (γ i)^2 ≤ (2/d^2)*Real.exp (d*|γ i|) := by
    have h0 : d^2*(γ i)^2/2 ≤ Real.exp (d*|γ i|) := by simpa [mul_pow,sq_abs] using hpoly
    have hh : (2/d^2)*Real.exp (d*|γ i|) = (2*Real.exp (d*|γ i|))/d^2 := by ring
    rw [hh]
    apply (le_div_iff₀ hD).mpr
    nlinarith only [h0]
  have h4 : (4:ℝ) ≤ 4*Real.exp (d*|γ i|) := by
    have h := Real.one_le_exp_iff.mpr hp
    linarith
  have hM : 4+(γ i)^2 ≤ M*Real.exp (d*|γ i|) := by
    unfold M
    rw [add_mul]
    linarith only [h4,hS]
  have he := mul_le_mul_of_nonneg_right hM (Real.exp_nonneg (-d*|γ i|))
  have hv : Real.exp (d*|γ i|)*Real.exp (-d*|γ i|) = 1 := by
    rw [← Real.exp_add]; have h : d*|γ i| + -d*|γ i| = 0 := by ring
    rw [h,Real.exp_zero]
  rw [mul_assoc,hv,mul_one] at he
  have hden : 0 < 4+(γ i)^2 := by positivity
  calc
    _ ≤ M/(4+(γ i)^2) := (le_div_iff₀ hden).mpr (by linarith only [he])
    _ = _ := by ring

theorem amp_norm_decay {v ε : ℝ} (hv : 0 ≤ v) (hε : |ε| ≤ 1) (γ : ℝ) :
    ‖amp ε γ v‖ ≤ Real.sqrt (2*Real.pi)*Real.exp (-Real.exp (-v)*|γ|) := by
  have h0 : 0 ≤ Real.sqrt (2*Real.pi)*Real.exp (-Real.exp (-v)*|γ|) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) h0).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),pow_two (Real.exp (-Real.exp (-v)*|γ|)),← Real.exp_add]
  have h : -Real.exp (-v)*|γ|+-Real.exp (-v)*|γ| = -2*|γ| * Real.exp (-v) := by ring
  rw [h]
  exact amp_sq_decay hv hε γ

theorem packet_summable {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1)
    (hR : Summable (fun i => 4/(4+(γ i)^2))) {ε v x : ℝ} (hε : |ε| ≤ 1) (hv : 0 ≤ v) :
    Summable (fun i => c i * amp ε (γ i) v * phase (-γ i) x) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((exp_summable γ hR (Real.exp_pos (-v))).mul_left (Real.sqrt (2*Real.pi)))
  intro i
  simp only [norm_mul,phase_norm,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (amp_norm_decay hv hε _)

theorem primitive_zero_packet_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {ε v x : ℝ} (hε : |ε| ≤ 1) (hv : 0 ≤ v) :
    Summable (fun i => c i * amp ε i.1.val.im v * phase (-i.1.val.im) x) := by
  apply packet_summable (fun i : Repeated χ => i.1.val.im) c hc _ hε hv
  have h := (primitive_repeat_row χ hχ hp hGRH 0).summable
  simpa only [zero_sub,neg_sq] using h

end GBLinnikMajorAnalyticSpectralSummability

#print axioms GBLinnikMajorAnalyticSpectralSummability.primitive_zero_packet_summable
