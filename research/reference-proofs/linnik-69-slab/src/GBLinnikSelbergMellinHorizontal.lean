import GBLinnikSelbergMellinPrime

open Complex Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace GBLinnikSelbergMellinHorizontal
open GBLinnikSelbergMellinPrime GBLinnikSelbergMellinStrip
open GBLinnikWeilDirichletPrime

theorem norm_kernel_strip {N δ b : ℝ} (hN : 1≤N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1)
    {σ : ℝ} (hσ : σ∈Icc (1/4:ℝ) b) (t : ℝ) :
    ‖kernel N δ (s σ t)‖ ≤ 31*N^b/(1+t^2) := by
  have hN' : 0<N := by linarith
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hN',re_s]
  have h := kernel_cauchy hδ₀ hδ₁ hσ.1 t
  have hh : N^σ ≤ N^b := Real.rpow_le_rpow_of_exponent_le hN hσ.2
  calc
    _ ≤ N^b*(31/(1+t^2)) := mul_le_mul hh h (norm_nonneg _) (Real.rpow_nonneg hN'.le _)
    _ = _ := by ring

theorem horizontal_vanish {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    {N δ a b : ℝ} (hN : 1≤N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) (ha : 1/4≤a) (hab : a≤b)
    (hu : Tendsto (fun i => |u i|) l atTop) (G : ℂ → ℂ)
    {C : ℝ} (hC : 0≤C)
    (hG : ∀ᶠ i in l, ∀ σ ∈ Icc a b, ‖G (s σ (u i))‖ ≤ C*(1+|u i|)) :
    Tendsto (fun i => ∫ x : ℝ in a..b, G (s x (u i))*kernel N δ (s x (u i))) l (𝓝 0) := by
  let D := ((b-a)*C)*(62*N^b)
  have henv : Tendsto (fun i => D*(|u i|)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp hu).const_mul D
  apply squeeze_zero_norm' _ henv
  filter_upwards [hG, hu.eventually (eventually_ge_atTop (1:ℝ))] with i hGi ht
  have harg : 0 < |u i| := by linarith
  have hratio : (1+|u i|)/(1+(u i)^2) ≤ 2*(|u i|)⁻¹ := by
    rw [← sq_abs (u i), ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) harg).mpr
    nlinarith
  have hh (x : ℝ) (hx : x∈Icc a b) :
      ‖G (s x (u i))*kernel N δ (s x (u i))‖ ≤ C*(62*N^b)*(|u i|)⁻¹ := by
    rw [norm_mul]
    calc
      _ ≤ (C*(1+|u i|))*(31*N^b/(1+(u i)^2)) :=
        mul_le_mul (hGi x hx) (norm_kernel_strip hN hδ₀ hδ₁ ⟨ha.trans hx.1,hx.2⟩ _) (norm_nonneg _) (by positivity)
      _ = (C*(31*N^b))*((1+|u i|)/(1+(u i)^2)) := by ring
      _ ≤ (C*(31*N^b))*(2*(|u i|)⁻¹) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun x => G (s x (u i))*kernel N δ (s x (u i))) (C:=C*(62*N^b)*(|u i|)⁻¹)
    (fun x hx => hh x (by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  convert he using 1 <;> unfold D <;> ring

end GBLinnikSelbergMellinHorizontal
#print axioms GBLinnikSelbergMellinHorizontal.horizontal_vanish
