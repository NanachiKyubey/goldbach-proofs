import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Order

open Complex DirichletCharacter
open scoped Topology
namespace GBLinnikMajorAnalyticCompletedZeros

/-- The ratified GRH hypothesis as needed for the primitive completed L-function. -/
def rightNonvanishing : Prop :=
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

namespace Primitive
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

noncomputable def completion (s : ℂ) : ℂ :=
  (q:ℂ)^(s/2) * χ.completedLFunction s

theorem factor_analytic (s : ℂ) : AnalyticAt ℂ (fun z : ℂ => (q:ℂ)^(z/2)) s := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [show (fun z : ℂ => (q:ℂ)^(z/2)) =
      (fun z => Complex.exp (Complex.log (q:ℂ) * (z/2))) from
        funext fun z => Complex.cpow_def_of_ne_zero hq _]
  fun_prop

theorem factor_nonzero (s : ℂ) : (q:ℂ)^(s/2) ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (NeZero.ne q)))

omit [NeZero q] in
theorem gamma_nonzero {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

theorem completion_differentiable (hχ : χ ≠ 1) :
    Differentiable ℂ (completion χ) := by
  apply Differentiable.mul
    (fun s => (factor_analytic (q:=q) s).differentiableAt)
    (DirichletCharacter.differentiable_completedLFunction hχ)

theorem completed_nonzero_right (h : rightNonvanishing) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1/2 < s.re) : χ.completedLFunction s ≠ 0 := by
  intro hz
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  apply h q χ s hs (Or.inl hχ)
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),hz,zero_div]

theorem completed_right_of_left (h : rightNonvanishing) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re < 1/2) : χ.completedLFunction s ≠ 0 := by
  have hinv : χ⁻¹ ≠ 1 := by simpa using hχ
  have hR : 1/2 < (1-s).re := by simp [sub_re]; linarith
  intro hz
  have hf := hp.completedLFunction_one_sub (1-s)
  rw [sub_sub_cancel,hz,eq_comm] at hf
  have hQ : (q:ℂ)^(1-s-1/2) ≠ 0 := by
    exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (NeZero.ne q)))
  exact completed_nonzero_right χ⁻¹ h hinv hR
    ((mul_eq_zero.mp hf).resolve_left (mul_ne_zero hQ (DirichletCharacter.rootNumber_ne_zero hp)))

/-- The zero set used in a Hadamard product is exactly the strip L-function
zero set, with no extra factors or missing gamma/trivial zeros. -/
theorem completion_zero_iff (h : rightNonvanishing) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (s : ℂ) :
    completion χ s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0 := by
  have hF : (q:ℂ)^(s/2) ≠ 0 := factor_nonzero (q:=q) s
  constructor
  · intro hz
    have hzC : χ.completedLFunction s = 0 := (mul_eq_zero.mp hz).resolve_left hF
    have hre : s.re = 1/2 := by
      rcases lt_trichotomy s.re (1/2) with hl | he | hr
      · exact False.elim (completed_right_of_left χ h hχ hp hl hzC)
      · exact he
      · exact False.elim (completed_nonzero_right χ h hχ hr hzC)
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hre
    refine ⟨by linarith,by linarith,?_⟩
    rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),hzC,zero_div]
  · rintro ⟨hs,_,hzL⟩
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0),div_eq_zero_iff] at hzL
    have hzC := hzL.resolve_right (gamma_nonzero χ hs)
    simp [completion,hzC]

theorem completion_nonzero (h : rightNonvanishing) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) : completion χ 0 ≠ 0 := by
  intro h0
  have hh := ((completion_zero_iff χ h hχ hp 0).mp h0).1
  norm_num at hh

omit [NeZero q] in
theorem gamma_inv_differentiable :
    Differentiable ℂ (fun z => (χ.gammaFactor z)⁻¹) := by
  rcases χ.even_or_odd with he | ho
  · simp_rw [he.gammaFactor_def]
    exact differentiable_Gammaℝ_inv
  · simp_rw [ho.gammaFactor_def]
    exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)

noncomputable def uncompletionFactor (z : ℂ) : ℂ :=
  (q:ℂ)^(-(z/2)) * (χ.gammaFactor z)⁻¹

theorem uncompletionFactor_analytic (z : ℂ) :
    AnalyticAt ℂ (uncompletionFactor χ) z := by
  have hp : AnalyticAt ℂ (fun w : ℂ => (q:ℂ)^(-(w/2))) z := by
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    rw [show (fun w : ℂ => (q:ℂ)^(-(w/2))) =
        (fun w => Complex.exp (Complex.log (q:ℂ) * (-(w/2)))) from
          funext fun w => Complex.cpow_def_of_ne_zero hq _]
    fun_prop
  exact hp.mul ((gamma_inv_differentiable χ).analyticAt z)

theorem uncompletionFactor_nonzero {z : ℂ} (hz : 0 < z.re) :
    uncompletionFactor χ z ≠ 0 := by
  unfold uncompletionFactor
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (NeZero.ne q))))
    (inv_ne_zero (gamma_nonzero χ hz))

theorem uncomplete_apply {z : ℂ} (hz : 0 < z.re) :
    χ.LFunction z = completion χ z * uncompletionFactor χ z := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  rw [χ.LFunction_eq_completed_div_gammaFactor z (Or.inl hz0)]
  unfold completion uncompletionFactor
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have he : (q:ℂ)^(z/2)*(q:ℂ)^(-(z/2)) = 1 := by
    rw [← Complex.cpow_add _ _ hq,add_neg_cancel,Complex.cpow_zero]
  calc
    _ = (1:ℂ) * χ.completedLFunction z * (χ.gammaFactor z)⁻¹ := by ring
    _ = _ := by rw [← he]; ring

/-- Hadamard multiplicity and analytic Dirichlet zero-count multiplicity coincide
in the critical strip. -/
theorem completion_orderAt (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    analyticOrderAt (completion χ) z = analyticOrderAt χ.LFunction z := by
  have hU : {w : ℂ | 0 < w.re} ∈ nhds z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have heq : χ.LFunction =ᶠ[nhds z]
      fun w => completion χ w * uncompletionFactor χ w := by
    filter_upwards [hU] with w hw
    exact uncomplete_apply χ hw
  have hc := (completion_differentiable χ hχ).analyticAt z
  have hfactor := uncompletionFactor_analytic χ z
  have hnonzero := uncompletionFactor_nonzero χ hz
  rw [analyticOrderAt_congr heq]
  change analyticOrderAt (completion χ) z = analyticOrderAt (completion χ * uncompletionFactor χ) z
  rw [analyticOrderAt_mul hc hfactor,
    hfactor.analyticOrderAt_eq_zero.mpr hnonzero,add_zero]

theorem completion_orderNatAt (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    analyticOrderNatAt (completion χ) z = analyticOrderNatAt χ.LFunction z :=
  congrArg ENat.toNat (completion_orderAt χ hχ hz)

end Primitive
end GBLinnikMajorAnalyticCompletedZeros

#print axioms GBLinnikMajorAnalyticCompletedZeros.Primitive.completion_zero_iff

#print axioms GBLinnikMajorAnalyticCompletedZeros.Primitive.completion_orderNatAt
