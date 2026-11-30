import GBLinnikMajorAnalyticContourHeights
import GBLinnikMajorAnalyticPrimeShift

open Complex Set Filter MeasureTheory Finset
open scoped Topology
namespace GBLinnikMajorAnalyticContourExhaust
open GBLinnikMajorAnalyticGammaLaplace
open GBLinnikMajorAnalyticContourHeights

noncomputable section

/-- If absolute ordinate tails are summable, every lower/upper height sequence
that diverges both ways exhausts the induced family of finite residue sums.
No monotonicity of the selected good heights is required. -/
theorem exhausting_sum {ι E : Type*} [NormedAddCommGroup E] {l : Filter ℕ}
    (γ : ι → ℝ) (w : ι → E) (hw : Summable w) (lo hi : ℕ → ℝ)
    (hlo : Tendsto lo l atBot) (hhi : Tendsto hi l atTop)
    (S : ℕ → Finset ι) (hS : ∀ n i, i∈S n ↔ lo n < γ i ∧ γ i < hi n) :
    Tendsto (fun n => ∑ i ∈ S n, w i) l (𝓝 (∑' i, w i)) := by
  classical
  have hT : Tendsto S l atTop := by
    refine tendsto_atTop.mpr (fun T => ?_)
    apply (Filter.eventually_all_finset T).mpr
    intro i hi'
    filter_upwards [(tendsto_atBot.mp hlo (γ i-1)),(tendsto_atTop.mp hhi (γ i+1))] with n hn hn'
    exact (hS n i).mpr ⟨by linarith,by linarith⟩
  exact hw.hasSum.comp hT

lemma exp_le_mul_row (t : ℝ) {d : ℝ} (hd : 0<d) :
    Real.exp (-d*|t|) ≤ ((4+2/d^2)/4)*(4/(4+t^2)) := by
  have h0 : 0≤d*|t| := by positivity
  have h := Real.pow_div_factorial_le_exp (d*|t|) h0 2
  have he : (d^2*t^2)/2 ≤ Real.exp (d*|t|) := by
    simpa [Nat.factorial,mul_pow,sq_abs] using h
  have h2 : t^2 ≤ (2/d^2)*Real.exp (d*|t|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := Real.one_le_exp_iff.mpr h0
  have H : (4+t^2) ≤ (4+2/d^2)*Real.exp (d*|t|) := by
    rw [add_mul]
    linarith
  have hv := mul_le_mul_of_nonneg_right H (Real.exp_nonneg (-d*|t|))
  rw [mul_assoc,← Real.exp_add, show d*|t| + -d*|t| = 0 by ring,Real.exp_zero,mul_one] at hv
  calc
    _ ≤ (4+2/d^2)/(4+t^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ = _ := by ring

/-- Absolute summability of the multiplicity-weighted Γ residues follows
directly from the genuine width-two row, without any zero-count estimate. -/
theorem residue_summable {ι : Type*} (ρ : ι → ℂ) (m : ι → ℕ)
    (hr : ∀ i, (ρ i).re = 1/2)
    (hS : Summable (fun i => (m i:ℝ)*(4/(4+(ρ i).im^2))))
    {z : ℂ} (hz : 0<z.re) :
    Summable (fun i => (m i:ℂ)*K z (ρ i)) := by
  obtain ⟨C,d,hC,hd,hB⟩ := K_exp_strip hz (show (0:ℝ)<1/2 by norm_num) (le_refl (1/2:ℝ))
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hS.mul_left (C*((4+2/d^2)/4)))
  intro i
  rw [norm_mul,Complex.norm_natCast]
  have hb := hB (ρ i) (hr i).ge (hr i).le
  have he := mul_le_mul_of_nonneg_left (exp_le_mul_row (ρ i).im hd) hC
  apply (mul_le_mul_of_nonneg_left (hb.trans he) (Nat.cast_nonneg (α:=ℝ) (m i))).trans_eq
  ring

end
end GBLinnikMajorAnalyticContourExhaust
#print axioms GBLinnikMajorAnalyticContourExhaust.exhausting_sum
#print axioms GBLinnikMajorAnalyticContourExhaust.residue_summable
