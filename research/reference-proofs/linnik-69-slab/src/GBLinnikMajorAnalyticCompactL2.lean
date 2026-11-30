import GBLinnikMajorAnalyticCompactRemainder

open MeasureTheory Set Complex Filter
namespace GBLinnikMajorAnalyticCompactL2
open GBLinnikMajorAnalyticCompactRemainder
open GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactGamma
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticPoissonActual (D)
open GBLinnikMajorAnalyticCompactSlice (energyScale)
open GBLinnikMajorAnalyticQuarterCert (pref)
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticContourPrincipalData (chi)
open GBLinnikMajorAnalyticWindow
noncomputable section

theorem l2_of_EN {L A B : ℝ} (hL : 0≤L) (hB : 0≤B)
    {S : ℝ→ℂ} {g : ℝ→ℝ} (hg0 : ∀ x, 0≤g x)
    (hg : IntervalIntegrable (fun x => (g x)^2) volume (-L) L)
    (hA : (∫ x in -L..L, (g x)^2)≤A)
    (hS : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc (-L) L), ‖S x‖≤g x+B) :
    √(∫ x in -L..L, ‖S x‖^2) ≤ √A+B*√(2*L) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-L) L)
  have hL' : -L≤L := by linarith
  haveI : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hg' : Integrable (fun x => (g x)^2) μ := hg.1
  have hgM : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ?_).2
    · simpa only [Real.norm_of_nonneg (hg0 _)] using hg'
    · have h := Real.continuous_sqrt.comp_aestronglyMeasurable hg'.aestronglyMeasurable
      simpa only [Function.comp_apply, Real.sqrt_sq (hg0 _)] using h
  have hbM : MemLp (fun _ : ℝ => B) 2 μ := memLp_const B
  have hSum := hgM.add hbM
  have hI : Integrable (fun x => (g x+B)^2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hSum.aestronglyMeasurable).1 hSum
    have hb (x : ℝ) : 0≤g x+B := add_nonneg (hg0 x) hB
    simpa only [Pi.add_apply,Real.norm_of_nonneg (hb _)] using h
  have hF : (∫ x, ‖S x‖^2 ∂μ) ≤ ∫ x, (g x+B)^2 ∂μ := by
    apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg ‖S x‖) hI
    filter_upwards [hS] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h1 := l2_add_le (μ:=μ) hg0 (fun _ => hB) hgM hbM
  rw [intervalIntegral.integral_of_le hL']
  rw [intervalIntegral.integral_of_le hL'] at hA
  have hμ : μ.real univ = 2*L := by
    unfold μ Measure.real
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have h2 : l2 μ (fun _ : ℝ => B) = B*√(2*L) := by
    unfold l2
    rw [integral_const,smul_eq_mul,hμ,mul_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB]
  calc
    _ ≤ l2 μ (fun x => g x+B) := Real.sqrt_le_sqrt hF
    _ ≤ l2 μ g+l2 μ (fun _ => B) := h1
    _ ≤ _ := by rw [h2]; exact add_le_add (Real.sqrt_le_sqrt hA) le_rfl

def vert (N q : ℕ) (U : ℝ) : ℝ :=
    (21/2)*pref*(paramN N)^(-(1/4:ℝ))*√U*D q U 0*2.088

lemma vert_nonneg {N q : ℕ} [NeZero q] {U : ℝ} (hU : 60≤U) : 0≤vert N q U := by
  have hD := GBLinnikMajorAnalyticPoissonActual.six_le_D (q:=q) hU (by norm_num : (0:ℝ)≤0)
  have hD0 : 0≤D q U 0 := by linarith
  have hU0 : 0≤U := by linarith
  unfold vert paramN
  positivity [pref_pos]

/-- Full actual compact primitive principal/nonprincipal squared-error
input before character orthogonality: two sharp L² addends, no fixed slack. -/
theorem primitive_l2 {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    √(∫ β in -L..L, ‖centered χ N β‖^2) ≤
      √(energyScale q U*2.088^2) + vert N q U*√(2*L) := by
  obtain ⟨⟨hId,hI,hG⟩,hR⟩ := GBLinnikMajorAnalyticCompactCertified.primitive χ hχ hp hGRH hN hL hU hV
  have hD := GBLinnikMajorAnalyticPoissonActual.six_le_D (q:=q) hU (by norm_num : (0:ℝ)≤0)
  apply l2_of_EN hL (g:=fun β => ‖∫ v, J v*packet (ι:=zeros χ) Subtype.val
    (fun r => analyticOrderNatAt χ.LFunction r.val) (paramN N) β v‖)
    (vert_nonneg hU) (fun _ => norm_nonneg _) hI hG
  rw [ae_restrict_iff' measurableSet_Ioc] at hId ⊢
  filter_upwards [hId] with β hb hβ
  obtain ⟨hRint,hβeq⟩ := hb hβ
  rw [hβeq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  apply add_le_add le_rfl
  apply transformed_pointwise (q:=q) hN hU hβ hV
    (by norm_num : (0:ℝ)≤23/4) (by norm_num : (0:ℝ)≤0) (by norm_num) _ ?_ hRint
  intro v
  simpa only [add_zero] using hR β v

theorem principal_l2 (hGRH : rightNonvanishing)
    {N : ℕ} (hN : 0<N) {L U : ℝ} (hL : 0≤L) (hU : 60≤U)
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U) :
    √(∫ β in -L..L, ‖centered chi N β‖^2) ≤
      √(energyScale 1 U*2.088^2) + vert N 1 U*√(2*L) := by
  obtain ⟨⟨hId,hI,hG⟩,hR⟩ := GBLinnikMajorAnalyticCompactCertified.principal hGRH hN hL hU hV
  have hD := GBLinnikMajorAnalyticPoissonActual.six_le_D (q:=1) hU (by norm_num : (0:ℝ)≤0)
  apply l2_of_EN hL (g:=fun β => ‖∫ v, J v*packet (ι:=XiZeros.NontrivialZero) Subtype.val
    (fun r => analyticOrderNatAt riemannZeta r.val) (paramN N) β v‖)
    (vert_nonneg hU) (fun _ => norm_nonneg _) hI hG
  rw [ae_restrict_iff' measurableSet_Ioc] at hId ⊢
  filter_upwards [hId] with β hb hβ
  obtain ⟨hRint,hβeq⟩ := hb hβ
  rw [hβeq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  apply add_le_add le_rfl
  apply transformed_pointwise (q:=1) hN hU hβ hV
    (by norm_num : (0:ℝ)≤13) (by norm_num : (0:ℝ)≤32/15) (by norm_num) _ ?_ hRint
  intro v
  simpa only [Nat.cast_one,one_mul] using hR β v

end
end GBLinnikMajorAnalyticCompactL2
#print axioms GBLinnikMajorAnalyticCompactL2.primitive_l2
#print axioms GBLinnikMajorAnalyticCompactL2.principal_l2
