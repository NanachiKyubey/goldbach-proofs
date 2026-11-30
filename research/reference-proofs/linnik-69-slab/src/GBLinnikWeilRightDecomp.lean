import GBLinnikMajorAnalyticCompletedZeros
import GBLinnikWeilDigammaActual
import GBLinnikWeilEulerBound

open Complex Filter
open scoped Topology
open Classical
namespace GBLinnikWeilRightDecomp
variable {q : ℕ} [NeZero q]
open GBLinnikMajorAnalyticCompletedZeros.Primitive

omit [NeZero q] in
theorem gamma_nonzero {s : ℂ} (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hp | hp
  · rw [hp.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [hp.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simp; linarith

private theorem diff_GammaR {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  unfold Gammaℝ
  apply DifferentiableAt.mul
  · exact (differentiableAt_id.neg.div_const (2:ℂ)).const_cpow
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  · apply DifferentiableAt.comp (f := fun z : ℂ => z/2) (x := s)
    · apply Complex.differentiableAt_Gamma
      intro n
      have hp : 0 < (s/2).re := by simp; linarith
      intro he
      simp [he] at hp
      exact (not_lt_of_ge (Nat.cast_nonneg n)) hp
    · exact differentiableAt_id.div_const (2:ℂ)

omit [NeZero q] in
theorem gamma_differentiable {s : ℂ} (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    DifferentiableAt ℂ χ.gammaFactor s := by
  rcases χ.even_or_odd with hp | hp
  · have hg : χ.gammaFactor = Gammaℝ := funext hp.gammaFactor_def
    rw [hg]
    exact diff_GammaR hs
  · have hg : χ.gammaFactor = (fun s : ℂ => Gammaℝ (s+1)) := funext hp.gammaFactor_def
    rw [hg]
    exact (diff_GammaR (by simp; linarith : 0 < (s+1).re)).comp s (differentiableAt_id.add_const _)

theorem log_deriv_normalized_right (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completion χ) s =
      Complex.log (q:ℂ)/2 + logDeriv χ.gammaFactor s + logDeriv χ.LFunction s := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hPowD : DifferentiableAt ℂ (fun z : ℂ => (q:ℂ)^(z/2)) s :=
    (differentiableAt_id.div_const (2:ℂ)).const_cpow (Or.inl hq)
  have hpN : (q:ℂ)^(s/2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq)
  have hC := χ.completedLFunction_ne_zero_of_one_le_re (Or.inl hχ) hs.le
  unfold completion
  rw [logDeriv_fun_mul s hpN hC hPowD ((DirichletCharacter.differentiable_completedLFunction hχ) s)]
  have hPow : logDeriv (fun z : ℂ => (q:ℂ)^(z/2)) s = Complex.log (q:ℂ)/2 := by
    have hd : DifferentiableAt ℂ (fun z : ℂ => z/2) s := differentiableAt_id.div_const _
    rw [logDeriv_apply, Complex.deriv_const_cpow hd,
      deriv_div_const, deriv_id'', mul_div_cancel_right₀ _ hpN]
    ring
  have hEq : χ.LFunction =ᶠ[𝓝 s] (fun z => χ.completedLFunction z / χ.gammaFactor z) := by
    have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show 0 < s.re; linarith)
    filter_upwards [hmem] with z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact χ.LFunction_eq_completed_div_gammaFactor z (Or.inl hz0)
  have hh := (logDeriv_congr_nhds hEq).eq_of_nhds
  rw [logDeriv_fun_div s hC (gamma_nonzero χ (by linarith))
    ((DirichletCharacter.differentiable_completedLFunction hχ) s) (gamma_differentiable χ (by linarith))] at hh
  rw [hPow,hh]
  ring

theorem logDeriv_gammaR_eq_digamma {z : ℂ} (hΓ : Gammaℝ z ≠ 0) :
    logDeriv Gammaℝ z = (-Complex.log (Real.pi : ℂ) + digamma (z / 2)) / 2 := by
  let p (w : ℂ) := (Real.pi : ℂ) ^ (-w / 2)
  let G (w : ℂ) := Gamma (w / 2)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpn : p z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hπ)
  have hGn : G z ≠ 0 := by
    intro h
    change Gamma (z / 2) = 0 at h
    exact hΓ (by simp [Gammaℝ_def, h])
  have hn (n : ℕ) : z / 2 ≠ -(n : ℂ) := fun h => hGn ((Gamma_eq_zero_iff _).mpr ⟨n, h⟩)
  have hpd : HasDerivAt p (-(1 / 2) * Complex.log (Real.pi : ℂ) * p z) z := by
    have hd : HasDerivAt (fun w : ℂ => -w / 2) (-(1 / 2)) z := by
      simpa only [neg_div, Pi.neg_apply, id_eq] using! ((hasDerivAt_id z).neg).div_const (2 : ℂ)
    convert hd.const_cpow (.inl hπ) using 1
    simp only [p]
    ring
  have hGd : DifferentiableAt ℂ G z :=
    (differentiableAt_Gamma _ hn).comp z ((hasDerivAt_id z).div_const (2 : ℂ)).differentiableAt
  have hlp : logDeriv p z = -(1 / 2) * Complex.log (Real.pi : ℂ) := by
    rw [logDeriv_apply, hpd.deriv, mul_div_cancel_right₀ _ hpn]
  have hlG : logDeriv G z = (1 / 2) * digamma (z / 2) :=
    ((hasDerivAt_id z).div_const (2 : ℂ)).logDeriv_Gamma hn
  rw [show Gammaℝ = (fun w => p w * G w) from rfl,
    logDeriv_fun_mul (f := p) (g := G) z hpn hGn hpd.differentiableAt hGd, hlp, hlG]
  ring

/-- The archimedean part of the reflected logarithmic derivative is a digamma value at the
parity-shifted argument. -/
theorem logDeriv_gammaFactor_eq_digamma {N : ℕ} {χ : DirichletCharacter ℂ N}
    {z : ℂ} (hΓ : χ.gammaFactor z ≠ 0) :
    logDeriv χ.gammaFactor z =
      (-Complex.log (Real.pi : ℂ) + digamma ((z + if χ.Even then (0 : ℂ) else 1) / 2)) / 2 := by
  rcases χ.even_or_odd with he | ho
  · rw [funext he.gammaFactor_def] at hΓ ⊢
    simpa only [ite_eq_left he, add_zero] using logDeriv_gammaR_eq_digamma hΓ
  · rw [funext ho.gammaFactor_def] at hΓ ⊢
    have hG := (differentiable_Gammaℝ_inv (z + 1)).inv (inv_ne_zero hΓ)
    change DifferentiableAt ℂ (fun w => ((Gammaℝ w)⁻¹)⁻¹) (z + 1) at hG
    rw [logDeriv_fun_comp (f := Gammaℝ) (g := fun w : ℂ => w + 1)
      (by simpa only [inv_inv] using hG)
      (differentiableAt_id.add_const 1)]
    simp only [deriv_add_const, deriv_id'', mul_one, ite_eq_right ho.not_even]
    exact logDeriv_gammaR_eq_digamma hΓ


#print axioms log_deriv_normalized_right
#print axioms logDeriv_gammaFactor_eq_digamma
end GBLinnikWeilRightDecomp
