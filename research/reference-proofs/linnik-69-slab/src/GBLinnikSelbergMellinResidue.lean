import GBLinnikSelbergMellinPrime

open Complex Set MeasureTheory
noncomputable section
namespace GBLinnikSelbergMellinResidue
open GBLinnikSelbergMellinPrime GBLinnikSelbergMellinStrip

lemma zero_kernel_le {N δ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1)
    {z : ℂ} (hz : z.re=1/2) :
    ‖kernel N δ z‖ ≤ 31*Real.sqrt N*(4/(4+z.im^2)) := by
  have he : z = point (1/2) z.im := by
    apply Complex.ext
    · simpa [point,mul_re] using hz
    · simp [point,mul_im]
  have h := kernel_cauchy hδ₀ hδ₁ (by norm_num : (1/4:ℝ)≤1/2) z.im
  rw [← he] at h
  have hh : (1+z.im^2)⁻¹ ≤ 4/(4+z.im^2) := by
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN,hz,← Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.sqrt N*(31/(1+z.im^2)) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N)
    _ = 31*Real.sqrt N*(1+z.im^2)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem residue_summable {ι : Type*} (ρ : ι→ℂ) (m : ι→ℕ) (hρ : ∀ i, (ρ i).re=1/2)
    (hS : Summable (fun i => (m i:ℝ)*(4/(4+(ρ i).im^2))))
    {N δ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    Summable (fun i => (m i:ℂ)*kernel N δ (ρ i)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hS.mul_left (31*Real.sqrt N))
  intro i
  rw [norm_mul,Complex.norm_natCast]
  convert mul_le_mul_of_nonneg_left (zero_kernel_le hN hδ₀ hδ₁ (hρ i)) (Nat.cast_nonneg (α:=ℝ) (m i))
    using 1 <;> ring

end GBLinnikSelbergMellinResidue
#print axioms GBLinnikSelbergMellinResidue.residue_summable
