import GBLinnikMajorAnalyticCompactProfile
import GBLinnikMajorAnalyticCompactCauchy

open MeasureTheory Set Complex
namespace GBLinnikMajorAnalyticCompactGamma
open GBLinnikMajorAnalyticCompactProfile GBLinnikMajorAnalyticCompactSlice
open GBLinnikMajorAnalyticCompactCauchy
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikE2SignedGamma
open GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow XiZeros

noncomputable section

def frequency (lam β v : ℝ) : ℝ := -(2*Real.pi/lam)*β-shiftRate*v

def packet {ι : Type*} (ρ : ι → ℂ) (m : ι → ℕ) (lam β v : ℝ) : ℂ :=
    ∑' i, (m i:ℂ)*K (Z lam (frequency lam β v)) (ρ i)

lemma packet_meas {ι : Type*} [Countable ι] (ρ : ι → ℂ) (m : ι → ℕ)
    {lam : ℝ} (hlam : 0<lam) : Measurable (fun p : ℝ × ℝ => packet ρ m lam p.1 p.2) := by
  unfold packet
  apply Measurable.tsum
  intro i
  apply Continuous.measurable
  have hCont : Continuous (fun p : ℝ×ℝ => Z lam (frequency lam p.1 p.2)) := by
    unfold frequency Z
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  have hy : Z lam (frequency lam p.1 p.2) ∈ slitPlane := by
    exact mem_slitPlane_iff.mpr (Or.inl (by rwa [Z_re]))
  have hc := hCont.continuousAt (x:=p)
  unfold K
  exact continuousAt_const.mul ((hc.cpow continuousAt_const hy).mul continuousAt_const)

lemma covers {lam L U v : ℝ} (h : 2*Real.pi*L/lam+16*shiftRate ≤ U) :
    2*Real.pi*L/lam+|-(shiftRate*v)| ≤ ell U v := by
  rw [abs_neg,abs_mul,abs_of_pos shiftRate_pos]
  exact ell_covers h

private theorem xi_countable : Countable NontrivialZero := by
  let Z0 : Set ℂ := {s | riemannXi s = 0}
  have h0 : riemannXi 0 ≠ 0 := xi_ne_zero_at_trivial_points.1
  have hA : AnalyticOnNhd ℂ riemannXi univ :=
    xi_entire.differentiableOn.analyticOnNhd isOpen_univ
  have hCo : Z0ᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete h0
  have hDis := (compl_mem_codiscrete_iff.mp hCo).2
  have hCt := (HereditarilyLindelofSpace.isLindelof Z0).countable_of_isDiscrete hDis
  let f : NontrivialZero → Z0 := fun z => ⟨z.val,(xi_zeros_are_nontrivial_zeros _).2 ⟨z,rfl⟩⟩
  have hInj : Function.Injective f := by
    intro z w he
    exact Subtype.ext (congrArg (fun j : Z0 => j.val) he)
  let _ : Countable Z0 := hCt.to_subtype
  exact hInj.countable

/-- C=17 shifted compact convolution bound for the actual primitive
nonprincipal Γ residue packet. The only scalar input is the independently
certified full kernel mass 2.081, not any pointwise spectral hypothesis. -/
theorem nonprincipal_compact_gamma {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {lam L U : ℝ} (hlam : 0<lam) (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/lam+16*shiftRate≤U)
    (hMass : (∫ v : ℝ, ‖GBLinnikLaplaceTail.kernel (6/5) v‖)≤2.081) :
    let G := packet (Subtype.val : zeros χ → ℂ) (fun r => analyticOrderNatAt χ.LFunction r.val) lam
    (∀ᵐ β ∂(volume : Measure ℝ).restrict (Ioc (-L) L),
      Integrable (fun v => GBLinnikLaplaceTail.kernel (6/5) v*G β v)) ∧
    IntervalIntegrable (fun β => ‖∫ v, GBLinnikLaplaceTail.kernel (6/5) v*G β v‖^2) volume (-L) L ∧
    (∫ β in -L..L, ‖∫ v, GBLinnikLaplaceTail.kernel (6/5) v*G β v‖^2) ≤
      energyScale q U*2.088^2 := by
  intro G
  let _ : Countable (zeros χ) := zeros_countable χ hχ hp hGRH
  let μ := (volume : Measure ℝ).restrict (Ioc (-L) L)
  let J := GBLinnikLaplaceTail.kernel (6/5)
  have hKm : Measurable J := (GBLinnikLaplaceTail.kernel_continuous _ (by norm_num)).measurable
  have hm := weighted_mass hU hMass
  have hU' (v : ℝ) : 60≤ell U v := hU.trans (ell_ge U v)
  have hβ : -L≤L := by linarith
  have hg (v : ℝ) : IntervalIntegrable (fun β => ‖G β v‖^2) volume (-L) L ∧
      (∫ β in -L..L, ‖G β v‖^2)≤ energyScale q (ell U v) := by
    have hw := nonprincipal_slice χ hχ hp hGRH hlam hL (hU' v) (covers (v:=v) hV)
    simpa only [G, packet, frequency, sub_eq_add_neg] using hw
  have hA : 0≤energyScale q U := by unfold energyScale; positivity
  have hJ := convolution_sq_integrable (μ:=μ) J G (profile U) (profile_pos (show 0≤U by linarith)) hKm (profile_meas U)
    (packet_meas _ _ hlam) hm.1 hA (fun v => (hg v).1.1)
    (fun v => by
      have h := (hg v).2.trans (energy_growth (q:=q) hU v)
      rw [intervalIntegral.integral_of_le hβ] at h
      exact h)
  refine ⟨hJ.1,(intervalIntegrable_iff_integrableOn_Ioc_of_le hβ).2 hJ.2.1,?_⟩
  rw [intervalIntegral.integral_of_le hβ]
  exact hJ.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg (fun v => by positivity [profile_pos (show 0≤U by linarith) v])) hm.2 2) hA)

/-- Same spectral convolution inequality for genuine ζ nontrivial zeros;
the C=17 estimate already absorbed the principal-row offset. -/
theorem principal_compact_gamma (hGRH : rightNonvanishing)
    {lam L U : ℝ} (hlam : 0<lam) (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/lam+16*shiftRate≤U)
    (hMass : (∫ v : ℝ, ‖GBLinnikLaplaceTail.kernel (6/5) v‖)≤2.081) :
    let G := packet (ι:=NontrivialZero) (Subtype.val : NontrivialZero → ℂ) (fun r => analyticOrderNatAt riemannZeta r.val) lam
    (∀ᵐ β ∂(volume : Measure ℝ).restrict (Ioc (-L) L),
      Integrable (fun v => GBLinnikLaplaceTail.kernel (6/5) v*G β v)) ∧
    IntervalIntegrable (fun β => ‖∫ v, GBLinnikLaplaceTail.kernel (6/5) v*G β v‖^2) volume (-L) L ∧
    (∫ β in -L..L, ‖∫ v, GBLinnikLaplaceTail.kernel (6/5) v*G β v‖^2) ≤
      energyScale 1 U*2.088^2 := by
  intro G
  let _ : Countable NontrivialZero := xi_countable
  let μ := (volume : Measure ℝ).restrict (Ioc (-L) L)
  let J := GBLinnikLaplaceTail.kernel (6/5)
  have hKm : Measurable J := (GBLinnikLaplaceTail.kernel_continuous _ (by norm_num)).measurable
  have hm := weighted_mass hU hMass
  have hU' (v : ℝ) : 60≤ell U v := hU.trans (ell_ge U v)
  have hβ : -L≤L := by linarith
  have hg (v : ℝ) : IntervalIntegrable (fun β => ‖G β v‖^2) volume (-L) L ∧
      (∫ β in -L..L, ‖G β v‖^2)≤ energyScale 1 (ell U v) := by
    have hw := principal_slice hGRH hlam hL (hU' v) (covers (v:=v) hV)
    simpa only [G, packet, frequency, sub_eq_add_neg] using hw
  have hA : 0≤energyScale 1 U := by unfold energyScale; positivity
  have hJ := convolution_sq_integrable (μ:=μ) J G (profile U) (profile_pos (show 0≤U by linarith)) hKm (profile_meas U)
    (packet_meas (ι:=NontrivialZero) Subtype.val (fun r => analyticOrderNatAt riemannZeta r.val) hlam) hm.1 hA (fun v => (hg v).1.1)
    (fun v => by
      have h := (hg v).2.trans (energy_growth (q:=1) hU v)
      rw [intervalIntegral.integral_of_le hβ] at h
      exact h)
  refine ⟨hJ.1,(intervalIntegrable_iff_integrableOn_Ioc_of_le hβ).2 hJ.2.1,?_⟩
  rw [intervalIntegral.integral_of_le hβ]
  exact hJ.2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg (fun v => by positivity [profile_pos (show 0≤U by linarith) v])) hm.2 2) hA)

end
end GBLinnikMajorAnalyticCompactGamma
#print axioms GBLinnikMajorAnalyticCompactGamma.nonprincipal_compact_gamma
#print axioms GBLinnikMajorAnalyticCompactGamma.principal_compact_gamma
