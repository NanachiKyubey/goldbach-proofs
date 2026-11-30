import GBLinnikMajorAnalyticContourArch
import GBLinnikMajorAnalyticContourVertical

open Complex Filter Set MeasureTheory
open scoped Topology
namespace GBLinnikMajorAnalyticContourZeroFamily
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticHadamardBridge
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticActualRow
open GBLinnikMajorAnalyticContourCanonical GBLinnikMajorAnalyticContourHeights
open GBLinnikMajorAnalyticContourArch
open GBLinnikMajorAnalyticRowsRepeated

noncomputable section

/-- Finite bounded-height subset of a possibly repeated zero family follows from
summability of its Lorentzian row at zero. -/
theorem window_finite {ι : Type*} (γ : ι → ℝ) {T : ℝ} (hT : 0≤T)
    (hS : Summable (fun i => 4/(4+(γ i)^2))) :
    ({i | |γ i|≤T}:Set ι).Finite := by
  let D := 4/(4+T^2)
  have hD : 0<D := by unfold D; positivity
  have he : ∀ᶠ i in cofinite, 4/(4+(γ i)^2) < D := (tendsto_order.mp hS.tendsto_cofinite_zero).2 _ hD
  apply (Filter.eventually_cofinite.mp he).subset
  intro i hi
  have hb := pow_le_pow_left₀ (abs_nonneg (γ i)) (show |γ i|≤T from hi) 2
  rw [sq_abs] at hb
  exact not_lt_of_ge (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hb]))

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)

include hχ hp hGRH

theorem primitive_group_row (t : ℝ) :
    HasSum (fun r : zeros χ => (GBLinnikMajorAnalyticRowsRepeated.multiplicity χ r:ℝ)*(4/(4+(t-r.val.im)^2)))
       (2*(logDeriv (completion χ) (point (5/2) t)).re) := by
  have h := dirichlet_row χ hχ hp hGRH (actual_canonical χ hχ hp hGRH)
    (σ:=5/2) (by norm_num) t
  norm_num [lorentz,GBLinnikMajorAnalyticRowsRepeated.multiplicity] at h ⊢
  exact h

theorem primitive_log_bound :
    ∃ A : ℝ, 0≤A ∧ ∀ s : ℂ, (1/4:ℝ) ≤ s.re → ∀ d : ℝ, 0<d →
      (∀ r : zeros χ, d≤‖s-r.val‖) →
      ‖logDeriv χ.LFunction s‖ ≤ A*(1+‖s‖+‖s‖^2/d) := by
  have hI (i : zeros χ) : ‖i.val‖^2 = 1/4 + i.val.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH i]
    ring
  have hρ (i : zeros χ) : i.val ≠ 0 := by
    intro h
    have hv := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH i
    norm_num [h] at hv
  have hS₀ := (primitive_group_row χ hχ hp hGRH 0).summable
  simp only [zero_sub,neg_sq] at hS₀
  have hS : Summable (fun i : zeros χ => (mult χ i:ℝ)/‖i.val‖^2) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hS₀.mul_left 4)
    intro i
    rw [hI]
    have hM : (mult χ i:ℝ) = (GBLinnikMajorAnalyticRowsRepeated.multiplicity χ i:ℝ) := by rw [mult_eq_actual χ hχ hp hGRH i]; rfl
    rw [hM]
    have hD : (1:ℝ)/(1/4+i.val.im^2) ≤ 4*(4/(4+i.val.im^2)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg i.val.im]
    convert mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) (GBLinnikMajorAnalyticRowsRepeated.multiplicity χ i)) using 1 <;> ring
  obtain ⟨A,B,hA,hB,hCan⟩ :=
    canonical_bound (completion χ) (Subtype.val : zeros χ → ℂ) (mult χ)
      (actual_canonical χ hχ hp hGRH) hS hρ
  let Q := ‖Complex.log (q:ℂ)/2‖
  let G := ‖Complex.log (Real.pi:ℂ)‖ + 36 + ‖digamma (1:ℂ)‖
  refine ⟨A+B+Q+G,by unfold Q G; positivity,?_⟩
  intro s hs d hd hDist
  have hF : completion χ s ≠ 0 := by
    intro h
    simpa using lt_of_lt_of_le hd (hDist ⟨s,h⟩)
  have hC : χ.completedLFunction s ≠ 0 := by
    intro he
    exact hF (by simp [completion,he])
  have hh := hCan s hF d hd hDist
  have hg := gammaFactor_growth χ hs
  have hL : logDeriv χ.LFunction s = logDeriv (completion χ) s -
      (Complex.log (q:ℂ)/2 + logDeriv χ.gammaFactor s) := by
    rw [log_deriv_normalized_nonzero χ hχ (by linarith) hC]
    ring
  have he : ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv (completion χ) s‖ + Q + ‖logDeriv χ.gammaFactor s‖ := by
    rw [hL]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans_eq (by unfold Q; ring))
  have hn := norm_nonneg s
  have hx : 0≤‖s‖^2/d := by positivity
  have hq : 0≤Q := norm_nonneg _
  have hG : 0≤G := by unfold G; positivity
  have hg' : ‖logDeriv χ.gammaFactor s‖ ≤ G*(1+‖s‖) := hg
  have hb : ‖s‖*(1+‖s‖/d) = ‖s‖+‖s‖^2/d := by ring
  rw [hb] at hh
  nlinarith only [he,hh,hg',mul_nonneg hA hn,mul_nonneg hA hx,mul_nonneg hB hx,
    mul_nonneg hq hn,mul_nonneg hq hx,mul_nonneg hG hx,hB]

end
end GBLinnikMajorAnalyticContourZeroFamily
#print axioms GBLinnikMajorAnalyticContourZeroFamily.primitive_log_bound
