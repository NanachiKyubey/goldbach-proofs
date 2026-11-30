import GBLinnikMajorAnalyticHadamardInputs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.MulChar.Lemmas

open Complex Filter Finset
open scoped ComplexConjugate Topology
namespace GBLinnikMajorAnalyticActualRow
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticCompletionOrder GBLinnikMajorAnalyticHadamardInputs
  GBLinnikMajorAnalyticGlobalRow

section
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
theorem LSeries_conj_inv (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeries (fun n : ℕ => χ⁻¹ (n:ZMod q)) s =
      conj (LSeries (fun n : ℕ => χ (n:ZMod q)) (conj s)) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,map_div₀]
  have harg : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  have hc := Complex.conj_cpow (n:ℂ) s harg
  simp only [map_natCast] at hc
  rw [← hc]
  congr 1
  symm
  exact MulChar.star_apply' χ _

omit [NeZero q] in
theorem gamma_conj_inv (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (χ⁻¹).gammaFactor s = conj (χ.gammaFactor (conj s)) := by
  rcases χ.even_or_odd with hχ | hχ
  · have hi : (χ⁻¹).Even := by
      change χ⁻¹ (-1) = 1
      rw [← MulChar.star_apply', hχ]
      simp
    rw [hi.gammaFactor_def,hχ.gammaFactor_def,Complex.Gammaℝ_conj,Complex.conj_conj]
  · have hi : (χ⁻¹).Odd := by
      change χ⁻¹ (-1) = -1
      rw [← MulChar.star_apply', hχ]
      simp
    rw [hi.gammaFactor_def,hχ.gammaFactor_def]
    have hh : conj (conj s+1) = s+1 := by simp
    rw [← Complex.Gammaℝ_conj,hh]

theorem completed_conj_inv_right (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    (χ⁻¹).completedLFunction s = conj (χ.completedLFunction (conj s)) := by
  have hsc : 1 < (conj s).re := by simpa using hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hsc0 : conj s ≠ 0 := by rintro hz; rw [hz] at hsc; norm_num at hsc
  have hg (ψ : DirichletCharacter ℂ q) (z : ℂ) (hz : 0 < z.re) :
      ψ.gammaFactor z ≠ 0 := by
    rcases ψ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hz
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hleft := (χ⁻¹).LFunction_eq_completed_div_gammaFactor s (Or.inl hs0)
  have hright := χ.LFunction_eq_completed_div_gammaFactor (conj s) (Or.inl hsc0)
  have hL := LSeries_conj_inv χ s
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs, ← DirichletCharacter.LFunction_eq_LSeries _ hsc] at hL
  rw [hleft,hright,map_div₀,← gamma_conj_inv] at hL
  have hG := hg χ⁻¹ s (by linarith)
  exact (div_left_inj₀ hG).mp hL

theorem completed_conj_inv (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    (χ⁻¹).completedLFunction s = conj (χ.completedLFunction (conj s)) := by
  have hi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hχD := DirichletCharacter.differentiable_completedLFunction hχ
  have hRD : Differentiable ℂ (fun z => conj (χ.completedLFunction (conj z))) := by
    intro z
    have ht := (hχD (conj z)).hasDerivAt.conj_conj
    simpa only [Complex.conj_conj,Function.comp_def] using ht.differentiableAt
  have hL := (DirichletCharacter.differentiable_completedLFunction hi).differentiableOn.analyticOnNhd isOpen_univ
  have hR := hRD.differentiableOn.analyticOnNhd isOpen_univ
  apply congrFun (hL.eq_of_eventuallyEq hR (z₀ := (2:ℂ)) ?_) s
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with z hz
  exact completed_conj_inv_right χ z hz


theorem completion_conj_inv (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    completion χ⁻¹ s = conj (completion χ (conj s)) := by
  unfold completion
  rw [completed_conj_inv χ hχ,map_mul]
  have harg : (q:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  have he : conj ((q:ℂ)^(conj s/2)) = (q:ℂ)^(s/2) := by
    simpa only [map_natCast, map_div₀, map_ofNat] using
      (Complex.conj_cpow (q:ℂ) (s/2) harg).symm
  rw [he]

theorem dirichlet_row (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hCan : canonicalLogDeriv (completion χ) (fun s : zeros χ => s.val) (mult χ))
    {σ : ℝ} (hσ : 1/2 < σ) (t : ℝ) :
    HasSum (fun s : zeros χ => (analyticOrderNatAt χ.LFunction s.val : ℝ) *
       lorentz (σ-1/2) (t-s.val.im))
      (2*(logDeriv (completion χ) (point σ t)).re) := by
  have hf := completion_differentiable χ hχ
  have hFE (s : ℂ) :
      completion χ (1-s) = χ.rootNumber*conj (completion χ (conj s)) := by
    rw [completion_fe χ hp,completion_conj_inv χ hχ]
  have hR (t : ℝ) : completion χ (point σ t) ≠ 0 := by
    have hP : 1/2 < (point σ t).re := by simpa [point,Complex.mul_re] using hσ
    exact mul_ne_zero (factor_nonzero _) (completed_nonzero_right χ hGRH hχ hP)
  have h := global_row (completion χ) hf (fun s : zeros χ => s.val) (mult χ)
    (zero_re χ hχ hp hGRH) (DirichletCharacter.rootNumber_ne_zero hp) hFE hCan σ hR t
  simpa only [mult_eq_actual χ hχ hp hGRH] using h

/-- Normalization directly consumed by the Poisson/Fourier minor-arc theorem. -/
theorem dirichlet_poisson_row (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hCan : canonicalLogDeriv (completion χ) (fun s : zeros χ => s.val) (mult χ))
    {σ : ℝ} (hσ : 1/2 < σ) (t : ℝ) :
    HasSum (fun s : zeros χ => (analyticOrderNatAt χ.LFunction s.val : ℝ) *
       ((σ-1/2)/(Real.pi*((σ-1/2)^2+(t-s.val.im)^2))))
      ((logDeriv (completion χ) (point σ t)).re/Real.pi) := by
  have h := (dirichlet_row χ hχ hp hGRH hCan hσ t).div_const (2*Real.pi)
  convert h using 1
  · funext s
    unfold lorentz
    field_simp [Real.pi_ne_zero, (show 0 < (σ-1/2)^2+(t-s.val.im)^2 by positivity).ne']
  · ring

/-- A finite subwindow of actual critical zeros inherits the exact width-two
Lorentzian row bound needed by the Bochner window theorem. -/
theorem finite_hadamard_row (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hCan : canonicalLogDeriv (completion χ) (fun s : zeros χ => s.val) (mult χ))
    (t : ℝ) (Z : Finset (zeros χ)) :
    (∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s.val : ℝ) *
       (4/(4+(t-s.val.im)^2))) ≤ (2:ℝ)*(logDeriv (completion χ) (point (5/2) t)).re := by
  have hs := dirichlet_row χ hχ hp hGRH hCan (σ:=5/2) (by norm_num) t
  norm_num [lorentz] at hs
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum Z (fun s _ => by positivity)

end
end GBLinnikMajorAnalyticActualRow

#print axioms GBLinnikMajorAnalyticActualRow.dirichlet_poisson_row

#print axioms GBLinnikMajorAnalyticActualRow.finite_hadamard_row
