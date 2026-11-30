import GBLinnikMajorAnalyticCanonicalProduct
import GBLinnikMajorAnalyticXiCore
import GBLinnikMajorAnalyticXiGrowthCompat
import GBLinnikMajorAnalyticHadamardBridge

open Complex Filter Set
open scoped ComplexConjugate Topology
namespace GBLinnikMajorAnalyticXiRow
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCanonicalProduct
  GBLinnikMajorAnalyticGlobalRow XiZeros GBLinnikMajorAnalyticXiCore
  GBLinnikMajorAnalyticXiGrowthCompat Hadamard

private theorem xi_zero_countable : Countable NontrivialZero := by
  let Z : Set ℂ := {s | riemannXi s = 0}
  have h0 : riemannXi 0 ≠ 0 := xi_ne_zero_at_trivial_points.1
  have hA : AnalyticOnNhd ℂ riemannXi univ :=
    xi_entire.differentiableOn.analyticOnNhd isOpen_univ
  have hCo : Zᶜ ∈ codiscrete ℂ := hA.preimage_zero_mem_codiscrete h0
  have hDis := (compl_mem_codiscrete_iff.mp hCo).2
  have hCt := (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete hDis
  let f : NontrivialZero → Z := fun z => ⟨z.val,(xi_zeros_are_nontrivial_zeros _).2 ⟨z,rfl⟩⟩
  have hInj : Function.Injective f := by
    intro z w he
    have hv := congrArg (fun u : Z => u.val) he
    change z.val=w.val at hv
    exact Subtype.ext hv
  let _ : Countable Z := hCt.to_subtype
  exact hInj.countable

noncomputable def xiFamily : ZeroSetMultiplicity riemannXi where
  Zero := NontrivialZero
  z := Subtype.val
  isZero z := (xi_zeros_are_nontrivial_zeros _).2 ⟨z,rfl⟩
  mult z := analyticOrderNatAt riemannXi z.val
  mult_pos z := by
    have hz := (xi_zeros_are_nontrivial_zeros _).2 ⟨z,rfl⟩
    have hA (s : ℂ) : AnalyticAt ℂ riemannXi s := xi_entire.analyticAt s
    have h0 : analyticOrderAt riemannXi z.val ≠ 0 := (hA _).analyticOrderAt_ne_zero.mpr hz
    have hF : analyticOrderAt riemannXi z.val ≠ ⊤ := by
      intro he
      exact xi_ne_zero_at_trivial_points.1
        (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z.val hA).mp he) 0)
    exact Nat.pos_of_ne_zero (fun h => (ENat.toNat_eq_zero.mp h).elim h0 hF)

theorem xi_canonical :
    canonicalLogDeriv riemannXi (fun z : NontrivialZero => z.val)
      (fun z => analyticOrderNatAt riemannXi z.val) := by
  let Z := xiFamily
  let _ : Countable Z.Zero := xi_zero_countable
  have hF := riemannXi_hasFiniteOrder
  have hO := riemannXi_order_le_one
  have hZ : ∀ s : ℂ, riemannXi s = 0 ↔ ∃ z : Z.Zero, s = Z.z z := xi_zeros_are_nontrivial_zeros
  have hinj : Function.Injective Z.z := fun x y h => Subtype.ext h
  have hNZ (z : Z.Zero) : Z.z z ≠ 0 := by
    intro he
    have hz := Z.isZero z
    rw [he] at hz
    exact xi_ne_zero_at_trivial_points.1 hz
  have hmult (z : Z.Zero) : analyticOrderNatAt riemannXi (Z.z z) = Z.mult z := rfl
  have hS := Hadamard.General.summable_mult_div_norm_pow_of_order_le
    xi_entire hF (by norm_num : (0:ℝ) ≤ 1) hO Z hZ hinj hNZ hmult
  have hS' : Summable (fun z : NontrivialZero => (analyticOrderNatAt riemannXi z.val:ℝ)/‖z.val‖^2) := by
    norm_num at hS
    exact hS
  obtain ⟨g,hg,hEq⟩ := Hadamard.General.hadamard_factorization_general
    _ xi_entire hF (by norm_num : (0:ℝ) ≤ 1) hO Z hZ hinj hNZ hmult
  have hg₁ : g.natDegree ≤ 1 := by norm_num at hg; exact hg
  obtain ⟨A,B,hgAB⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hg₁
  refine canonical_from_product _ (fun s : NontrivialZero => s.val)
    (fun z => analyticOrderNatAt riemannXi z.val)
    (fun s hs z he => hs ((xi_zeros_are_nontrivial_zeros s).2 ⟨z,he⟩)) hNZ hS' A B ?_
  intro s
  have he := hEq s
  norm_num only [Nat.floor_one] at he
  change riemannXi s = Complex.exp (g.eval s) *
    (∏' j : (Σ i : NontrivialZero, Fin (analyticOrderNatAt riemannXi i.val)),
      weierstrass_E 1 (s/j.1.val)) at he
  rw [hgAB] at he
  simpa using he

theorem xi_row (hGRH : rightNonvanishing) {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    HasSum (fun z : NontrivialZero => (analyticOrderNatAt riemannZeta z.val : ℝ) *
      lorentz (σ-1/2) (t-z.val.im))
      (2*(logDeriv riemannXi (point σ t)).re) := by
  have hFE (z : ℂ) : riemannXi (1-z) = (1:ℂ)*conj (riemannXi (conj z)) := by
    rw [one_mul,← xi_conj, Complex.conj_conj]
    exact (xi_FE z).symm
  have hR (t : ℝ) : riemannXi (point σ t) ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := (xi_zeros_are_nontrivial_zeros _).1 h
    have h' := z.property.2.2
    rw [← hz] at h'
    have hS : (point σ t).re = σ := by simp [point,Complex.mul_re]
    linarith
  have h := global_row riemannXi xi_entire (fun z : NontrivialZero => z.val)
    (fun z => analyticOrderNatAt riemannXi z.val) (GBLinnikMajorAnalyticXiCore.xi_zero_re hGRH)
    one_ne_zero hFE xi_canonical σ hR t
  have hE (z : NontrivialZero) : analyticOrderNatAt riemannXi z.val =
      analyticOrderNatAt riemannZeta z.val :=
    GBLinnikMajorAnalyticXiCore.xi_order_eq_zeta z.property.2.1 z.property.2.2
  simpa only [hE] using h

theorem xi_poisson_row (hGRH : rightNonvanishing) {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    HasSum (fun z : NontrivialZero => (analyticOrderNatAt riemannZeta z.val : ℝ) *
      ((σ-1/2)/(Real.pi*((σ-1/2)^2+(t-z.val.im)^2))))
      ((logDeriv riemannXi (point σ t)).re/Real.pi) := by
  have h := (xi_row hGRH hs t).div_const (2*Real.pi)
  convert h using 1
  · funext z
    unfold lorentz
    have ha : 0 < σ-1/2 := by linarith
    field_simp [Real.pi_ne_zero, (show 0 < (σ-1/2)^2+(t-z.val.im)^2 by positivity).ne']
  · ring

/-- Direct input for the principal-case Poisson pairing: zeta zero trace,
completed-zeta derivative and both pole corrections in one normalization. -/
theorem xi_poisson_row_split_poles (hGRH : rightNonvanishing) {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    HasSum (fun z : NontrivialZero => (analyticOrderNatAt riemannZeta z.val : ℝ) *
      ((σ-1/2)/(Real.pi*((σ-1/2)^2+(t-z.val.im)^2))))
      ((logDeriv completedRiemannZeta (point σ t)).re/Real.pi +
        σ/(Real.pi*(σ^2+t^2)) + (σ-1)/(Real.pi*((σ-1)^2+t^2))) := by
  have h := xi_poisson_row hGRH hs t
  have hS : (point σ t).re = σ := by simp [point,Complex.mul_re]
  have hI : (point σ t).im = t := by simp [point,Complex.mul_im]
  rw [GBLinnikMajorAnalyticXiCore.xi_logDeriv_right (by rw [hS]; exact hs)] at h
  convert h using 1
  rw [Complex.add_re,Complex.add_re,Complex.inv_re,Complex.inv_re,Complex.normSq_apply,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,hS,hI,sub_zero]
  simp only [sq]
  rw [add_div,add_div]
  have hσ : 0 < σ := by linarith
  have hσ' : 0 < σ-1 := by linarith
  field_simp [Real.pi_ne_zero]

end GBLinnikMajorAnalyticXiRow
#print axioms GBLinnikMajorAnalyticXiRow.xi_poisson_row

#print axioms GBLinnikMajorAnalyticXiRow.xi_poisson_row_split_poles
