import GBLinnikE2GammaEnergy
import GBLinnikMajorAnalyticPrimitiveLaplaceBudget

open MeasureTheory Complex Set
namespace GBLinnikMajorAnalyticCompactSlice
open GBLinnikE2SignedGamma GBLinnikE2GammaEnergy
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticCriticalGamma
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticContourZeroFamily GBLinnikMajorAnalyticContourPrincipalData
open GBLinnikMajorAnalyticContourExhaust
open GBLinnikMajorAnalyticPoissonUniform GBLinnikMajorAnalyticPoissonActual
open GBLinnikE2Tail
open GBLinnikE2ActualCover (B)
open GBLinnikMajorAnalyticXiCore XiZeros

noncomputable section

/-- Sum over true finite multiplicity slots, not over distinct ordinates. -/
lemma repeat_complex {ι : Type*} (m : ι → ℕ) (f : ι → ℂ)
    (hs : Summable (fun i => ‖(m i:ℂ)*f i‖)) :
    (∑' j : (Σ i : ι, Fin (m i)), f j.1) = ∑' i, (m i:ℂ)*f i := by
  let g : (Σ i : ι, Fin (m i)) → ℂ := fun j => f j.1
  have hh (i : ι) : (∑' _ : Fin (m i), ‖f i‖) = ‖(m i:ℂ)*f i‖ := by
    simp [tsum_fintype, norm_mul,Complex.norm_natCast,nsmul_eq_mul]
  have hi (i : ι) : (∑' _ : Fin (m i), f i) = (m i:ℂ)*f i := by
    simp [tsum_fintype,nsmul_eq_mul]
  have hg : Summable g := by
    apply Summable.of_norm
    refine (summable_sigma_of_nonneg (fun j => norm_nonneg (g j))).mpr ⟨?_,?_⟩
    · intro i
      exact (hasSum_fintype _).summable
    · simpa only [g,hh] using hs
  rw [hg.tsum_sigma' (fun i => (hasSum_fintype (fun _ : Fin (m i) => f i)).summable)]
  simp only [g,hi]

/-- Rescale and translate an arbitrary interval into the symmetric signed
Gamma energy interval. Physical β has Jacobian λ/(2π). -/
theorem slice {E : ℝ → ℝ} {lam L U w : ℝ} (hlam : 0<lam) (hL : 0≤L)
    (hU : 2*Real.pi*L/lam+|w|≤U) (hE : ∀ x, 0≤E x)
    (hI : IntervalIntegrable E volume (-U) U) :
    (∫ β in -L..L, lam⁻¹*E (-(2*Real.pi/lam)*β + w)) ≤
      (∫ u in -U..U, E u)/(2*Real.pi) := by
  let k := 2*Real.pi/lam
  have hk : 0<k := by unfold k; positivity
  have hL' : -U≤(-k)*L+w := by
    have h0 := neg_abs_le w
    have h1 : k*L+|w|≤U := by unfold k; convert hU using 1 <;> ring
    linarith
  have hU' : (-k)*(-L)+w≤U := by
    have h0 := le_abs_self w
    have h1 : k*L+|w|≤U := by unfold k; convert hU using 1 <;> ring
    linarith
  have hle : (-k)*L+w≤(-k)*(-L)+w := by nlinarith only [mul_nonneg hk.le hL]
  have hU0 : -U≤U := hL'.trans (hle.trans hU')
  have hh : (∫ u in (-k)*L+w..(-k)*(-L)+w, E u) ≤ ∫ u in -U..U, E u := by
    rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hU0]
    exact setIntegral_mono_set hI.1 (Filter.Eventually.of_forall fun u => hE u)
      (Filter.Eventually.of_forall fun u hu => Ioc_subset_Ioc hL' hU' hu)
  change (∫ β in -L..L, lam⁻¹*E ((-k)*β+w)) ≤ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add _ (neg_ne_zero.mpr hk.ne'),
    smul_eq_mul,intervalIntegral.integral_symm (a:=(-k)*L+w) (b:=(-k)*(-L)+w),inv_neg]
  have hCoeff : lam⁻¹ * k⁻¹ = (2*Real.pi)⁻¹ := by
    unfold k
    field_simp [hlam.ne',Real.pi_ne_zero]
  rw [neg_mul_neg,← mul_assoc,hCoeff,div_eq_mul_inv,mul_comm (∫ u in -U..U, E u)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)


theorem slice_integrable {E : ℝ → ℝ} {lam L U w : ℝ} (hlam : 0<lam) (hL : 0≤L)
    (hU : 2*Real.pi*L/lam+|w|≤U)
    (hI : IntervalIntegrable E volume (-U) U) :
    IntervalIntegrable (fun β => lam⁻¹*E (-(2*Real.pi/lam)*β+w)) volume (-L) L := by
  let k := 2*Real.pi/lam
  have hk : 0<k := by unfold k; positivity
  have hU' : k*L+|w|≤U := by unfold k; convert hU using 1 <;> ring
  have hA : -U≤(-k)*L+w := by linarith [neg_abs_le w]
  have hB : (-k)*(-L)+w≤U := by linarith [le_abs_self w]
  have hO : (-k)*L+w≤(-k)*(-L)+w := by nlinarith only [mul_nonneg hk.le hL]
  have hI' : IntervalIntegrable E volume ((-k)*(-L)+w) ((-k)*L+w) := by
    apply hI.mono_set
    rw [uIcc_of_ge hO,uIcc_of_le (hA.trans (hO.trans hB))]
    exact Icc_subset_Icc hA hB
  have hAdd := hI'.comp_add_right w
  have hMul := hAdd.comp_mul_left (c:=-k)
  have he (x : ℝ) : ((-k)*x+w-w)/(-k)=x := by field_simp; ring
  rw [he,he] at hMul
  exact hMul.const_mul _

def energyScale (q : ℕ) (U : ℝ) := 17*U*(D q U 0)^2

/-- Actual grouped primitive nonprincipal Γ residue in physical β and
Fourier-shifted frequency. -/
theorem nonprincipal_slice {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {lam L U w : ℝ} (hlam : 0<lam) (hL : 0≤L) (hU0 : 60≤U)
    (hU : 2*Real.pi*L/lam+|w|≤U) :
    let G := fun β => ‖∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*
        K (Z lam (-(2*Real.pi/lam)*β+w)) r.val‖^2
    IntervalIntegrable G volume (-L) L ∧ (∫ β in -L..L, G β) ≤ energyScale q U := by
  intro G
  let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
  let E := energy lam γ (fun _ => 1)
  have hE : ∀ x, 0≤E x := by intro x; unfold E energy; positivity
  have hI := energy_continuous_halves lam hlam γ (fun _ => 1) (show 0≤U by linarith)
    (fun ε hε => nonprincipal_continuousOn χ hχ hp hGRH ε hε
       (coef lam γ (fun _ => 1)) (coef_bound lam γ (fun _ => 1) (fun _ => by simp)) (B U))
  have h0 := nonprincipal_gamma_energy χ hχ hp hGRH lam hlam (fun _ => 1) (fun _ => by simp) hU0
  have hS (u : ℝ) : lam⁻¹*E u =
     ‖∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K (Z lam u) r.val‖^2 := by
    have hz : 0<(Z lam u).re := by rwa [Z_re]
    have hRe (r : zeros χ) : r.val.re=1/2 := GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH r
    have hg := (primitive_group_row χ hχ hp hGRH 0).summable
    simp only [zero_sub,neg_sq,GBLinnikMajorAnalyticRowsRepeated.multiplicity] at hg
    have hGroup := (residue_summable (Subtype.val : zeros χ → ℂ)
      (fun r => analyticOrderNatAt χ.LFunction r.val) hRe hg hz).norm
    have hG := repeat_complex (GBLinnikMajorAnalyticRowsRepeated.multiplicity χ)
      (fun r : zeros χ => K (Z lam u) r.val) hGroup
    have he (i : Repeated χ) : rho (γ i) = i.1.val := by
      apply Complex.ext
      · rw [rho_re,hRe]
      · rw [rho_im]
        rfl
    unfold E energy
    rw [← mul_assoc,inv_mul_cancel₀ hlam.ne',one_mul]
    have hF : (∑' i : Repeated χ, (1:ℂ)*(Complex.Gamma (rho (γ i))*(Z lam u)^(-rho (γ i)))) =
        ∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K (Z lam u) r.val := by
      rw [← (show (∑' j : Repeated χ, K (Z lam u) j.1.val) =
          (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K (Z lam u) r.val) from hG)]
      apply tsum_congr
      intro r
      rw [one_mul,he]
      unfold K
      ring
    rw [hF]
  have h := slice (w:=w) hlam hL hU hE hI
  have hj := slice_integrable (w:=w) hlam hL hU hI
  have hh : (fun β => _) = G := funext (fun β => hS (-(2*Real.pi/lam)*β+w))
  rw [hh] at hj
  simp_rw [hS] at h
  exact ⟨hj,h.trans h0⟩

/-- Actual grouped principal Γ residue in physical β and
Fourier-shifted frequency. -/
theorem principal_slice (hGRH : rightNonvanishing)
    {lam L U w : ℝ} (hlam : 0<lam) (hL : 0≤L) (hU0 : 60≤U)
    (hU : 2*Real.pi*L/lam+|w|≤U) :
    let G := fun β => ‖∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*
        K (Z lam (-(2*Real.pi/lam)*β+w)) r.val‖^2
    IntervalIntegrable G volume (-L) L ∧ (∫ β in -L..L, G β) ≤ energyScale 1 U := by
  intro G
  let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
  let E := energy lam γ (fun _ => 1)
  have hE : ∀ x, 0≤E x := by intro x; unfold E energy; positivity
  have hI := energy_continuous_halves lam hlam γ (fun _ => 1) (show 0≤U by linarith)
    (fun ε hε => principal_continuousOn hGRH ε hε
       (coef lam γ (fun _ => 1)) (coef_bound lam γ (fun _ => 1) (fun _ => by simp)) (B U))
  have h0 := principal_gamma_energy hGRH lam hlam (fun _ => 1) (fun _ => by simp) hU0
  have hS (u : ℝ) : lam⁻¹*E u =
     ‖∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K (Z lam u) r.val‖^2 := by
    have hz : 0<(Z lam u).re := by rwa [Z_re]
    have hRe (r : NontrivialZero) : r.val.re=1/2 := xi_zero_re hGRH r
    have hg := (principal_group_row hGRH 0).summable
    simp only [zero_sub,neg_sq] at hg
    have hGroup := (residue_summable (Subtype.val : NontrivialZero → ℂ)
      (fun r => analyticOrderNatAt riemannZeta r.val) hRe hg hz).norm
    have hG := repeat_complex (fun r : NontrivialZero => analyticOrderNatAt riemannZeta r.val)
      (fun r : NontrivialZero => K (Z lam u) r.val) hGroup
    have he (i : RepeatedXi) : rho (γ i) = i.1.val := by
      apply Complex.ext
      · rw [rho_re,hRe]
      · rw [rho_im]
        rfl
    unfold E energy
    rw [← mul_assoc,inv_mul_cancel₀ hlam.ne',one_mul]
    have hF : (∑' i : RepeatedXi, (1:ℂ)*(Complex.Gamma (rho (γ i))*(Z lam u)^(-rho (γ i)))) =
        ∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K (Z lam u) r.val := by
      rw [← (show (∑' j : RepeatedXi, K (Z lam u) j.1.val) =
          (∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K (Z lam u) r.val) from hG)]
      apply tsum_congr
      intro r
      rw [one_mul,he]
      unfold K
      ring
    rw [hF]
  have h := slice (w:=w) hlam hL hU hE hI
  have hj := slice_integrable (w:=w) hlam hL hU hI
  have hh : (fun β => _) = G := funext (fun β => hS (-(2*Real.pi/lam)*β+w))
  rw [hh] at hj
  simp_rw [hS] at h
  exact ⟨hj,h.trans h0⟩

end
end GBLinnikMajorAnalyticCompactSlice
#print axioms GBLinnikMajorAnalyticCompactSlice.slice
#print axioms GBLinnikMajorAnalyticCompactSlice.nonprincipal_slice
#print axioms GBLinnikMajorAnalyticCompactSlice.principal_slice
