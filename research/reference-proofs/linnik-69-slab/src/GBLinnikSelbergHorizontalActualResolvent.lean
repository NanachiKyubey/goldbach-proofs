import GBLinnikSelbergHorizontalResolvent
import GBLinnikMajorAnalyticContourActualResolvent

open Complex Set
namespace GBLinnikSelbergHorizontalActualResolvent
open GBLinnikMajorAnalyticGlobalRow
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticHadamardBridge GBLinnikMajorAnalyticContourZeroFamily
open GBLinnikSelbergHorizontalResolvent
open GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow XiZeros
open GBLinnikMajorAnalyticPrincipalBudget
noncomputable section
set_option maxHeartbeats 1000000

theorem nonprincipal_difference {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (σ t d : ℝ) (hs : σ∈Icc (1/4:ℝ) 2) (hd : 0<d) (hd1 : d≤1)
    (hg : ∀ r : zeros χ, d≤|t-r.val.im|) :
    ‖logDeriv (completion χ) (point σ t)-logDeriv (completion χ) (point (5/2) t)‖ ≤
      (3/d:ℝ)*rowBudget q t := by
  have hF {v : ℝ} (hv : v ≠ 1/2) : completion χ (point v t) ≠ 0 := by
    intro hz
    have h := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH ⟨point v t,hz⟩
    apply hv
    simpa [point,Complex.mul_re] using h
  have hFleft : completion χ (point σ t) ≠ 0 := by
    intro h
    have he := hg ⟨point σ t,h⟩
    simp [point,mul_im] at he
    linarith
  have hEQ (r : zeros χ) :
      mult χ r = GBLinnikMajorAnalyticRowsRepeated.multiplicity χ r :=
    mult_eq_actual χ hχ hp hGRH r
  have hR := primitive_group_row χ hχ hp hGRH t
  have hS : HasSum (fun r : zeros χ => (mult χ r:ℝ)*(4/(4+(t-r.val.im)^2)))
      (2*(logDeriv (completion χ) (point (5/2) t)).re) := by
    simp_rw [hEQ]
    exact hR
  have h := canonical_difference (completion χ) (Subtype.val : zeros χ→ℂ) (mult χ)
    (actual_canonical χ hχ hp hGRH) (GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH)
    σ t d hs hd hd1 hg hFleft (hF (by norm_num)) hS.summable
  rw [hS.tsum_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (GBLinnikWeilDecompAssembly.completion_row_upper χ hχ t) (by positivity))

theorem principal_difference (hGRH : rightNonvanishing) (σ t d : ℝ) (hs : σ∈Icc (1/4:ℝ) 2)
    (hd : 0<d) (hd1 : d≤1) (hg : ∀ r : NontrivialZero, d≤|t-r.val.im|) :
    ‖logDeriv riemannXi (point σ t)-logDeriv riemannXi (point (5/2) t)‖ ≤
      (3/d:ℝ)*(rowBudget 1 t+32/15) := by
  have hF {v : ℝ} (hv : v ≠ 1/2) : riemannXi (point v t) ≠ 0 := by
    intro hz
    obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros _).mp hz
    have h := xi_zero_re hGRH r
    rw [← hr] at h
    apply hv
    simpa [point,Complex.mul_re] using h
  have hFleft : riemannXi (point σ t) ≠ 0 := by
    intro h
    obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros _).mp h
    have he := hg r
    rw [← hr] at he
    simp [point,mul_im] at he
    linarith
  have hR := xi_row hGRH (σ:=5/2) (by norm_num) t
  norm_num [lorentz] at hR
  have hS : HasSum (fun r : NontrivialZero => (analyticOrderNatAt riemannXi r.val:ℝ)*(4/(4+(t-r.val.im)^2)))
      (2*(logDeriv riemannXi (point (5/2) t)).re) := by
    have hEq (r : NontrivialZero) : analyticOrderNatAt riemannXi r.val =
        analyticOrderNatAt riemannZeta r.val := xi_order_eq_zeta r.property.2.1 r.property.2.2
    simp_rw [hEq]
    exact hR
  have h := canonical_difference riemannXi (fun r : NontrivialZero => r.val)
    (fun r => analyticOrderNatAt riemannXi r.val) xi_canonical (xi_zero_re hGRH)
    σ t d hs hd hd1 hg hFleft (hF (by norm_num)) hS.summable
  rw [hS.tsum_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (xi_row_budget t) (by positivity))


end
end GBLinnikSelbergHorizontalActualResolvent
#print axioms GBLinnikSelbergHorizontalActualResolvent.nonprincipal_difference
#print axioms GBLinnikSelbergHorizontalActualResolvent.principal_difference
