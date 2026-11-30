import GBLinnikSelbergMellinShift
import GBLinnikSelbergMellinRect
import GBLinnikSelbergHorizontalActual
import GBLinnikSelbergHorizontalGrowth
import GBLinnikSelbergQuarterActual

open Complex Set MeasureTheory Filter Finset
noncomputable section
namespace GBLinnikSelbergMellinActualShift
open GBLinnikSelbergMellinPrime GBLinnikSelbergMellinTransform GBLinnikSelbergMellinShift
open GBLinnikSelbergLogGoodHeight GBLinnikSelbergHorizontalGrowth
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticContourXiArch
open GBLinnikMajorAnalyticContourPrincipal GBLinnikMajorAnalyticContourPrincipalData
open GBLinnikWeilDirichletPrime (c s re_s)
open XiZeros
set_option maxHeartbeats 400000

lemma quarter_point_eq (t : ℝ) : GBLinnikSelbergQuarterKernel.p t = s (1/4) t := by
  unfold GBLinnikSelbergQuarterKernel.p s
  push_cast
  ring
lemma kernel_one {N δ : ℝ} :
    kernel N δ 1 = (N:ℂ)*(∫ u in (0:ℝ)..(1-δ), GBLinnikSelbergMellinIBP.f δ u) := by
  simp only [kernel, GBLinnikSelbergMellinIBP.mellin, GBLinnikSelbergMellinIBP.pw, sub_self, cpow_zero, cpow_one, mul_one]

/-- Actual primitive nonprincipal shifted sine-square cross-weight explicit
formula on the quarter line under GRH. No assumed contour or Mellin estimates. -/
theorem nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 1≤N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    (∑' n : ℕ, c χ n * weight δ (((n+1:ℕ):ℝ)/N)) =
      -(∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*kernel N δ r.val) +
      (1/(2*Real.pi):ℝ) • (∫ t : ℝ, -logDeriv χ.LFunction (s (1/4) t)*kernel N δ (s (1/4) t)) := by
  have hNp : 0<N := by linarith
  obtain ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hGap,hSinside,hSZ,hOrd,hres⟩ :=
    GBLinnikSelbergMellinRect.nonprincipal χ hχ hp hGRH hNp hδ₀ hδ₁
  obtain ⟨A,hA,hAb⟩ := exists_linear (q:=q) (c:=0) (D:=27/4) le_rfl (by norm_num)
  have hFa : AnalyticOnNhd ℂ χ.LFunction univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hF1 : χ.LFunction 1 ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have hH (n : ℕ) (t : ℝ) (ht : t∈({lo n,hi n}:Set ℝ)) (σ : ℝ) (hs : σ∈Icc (1/4:ℝ) 2) :
      ‖-logDeriv χ.LFunction (s σ t)+0/(s σ t-1)‖ ≤ A*(1+|t|) := by
    obtain ⟨hd,hd'⟩ := gap_range (q:=q) (c:=0) le_rfl t
    have hg : ∀ r : zeros χ, gap q 0 t≤|t-r.val.im| := by
      rcases (Set.mem_insert_iff.mp ht) with h|h
      · subst t; exact (hGap n).1
      · rw [Set.mem_singleton_iff] at h
        subst t; exact (hGap n).2
    have h := GBLinnikSelbergHorizontalActual.nonprincipal_left_norm χ hχ hp hGRH σ t
      (gap q 0 t) hs hd hd' hg
    simp only [zero_div,add_zero,norm_neg]
    apply h.trans
    simpa only [add_zero] using hAb t
  have hLeft := GBLinnikSelbergQuarterActual.nonprincipal_integrable χ hχ hp hGRH hNp hδ₀ hδ₁
  have e := exact_shift χ hN hδ₀ hδ₁ (a:=1/4) (b:=2) (by norm_num) (by norm_num) (by norm_num)
    χ.LFunction 0 (hFa.mono (subset_univ _)) hF1 lo hi hlo hhi hloabs hhiabs hSign S _
    hSZ hSinside hOrd hres (fun t => by rw [zero_div,add_zero]) hA hH (by simpa only [zero_div,add_zero,kernel,mul_assoc,quarter_point_eq] using hLeft)
  simpa only [zero_mul,zero_sub,zero_div,add_zero] using e

/-- Actual zeta shifted sine-square explicit formula with pole and quarter
line. The pole term is exactly the unweighted Mellin moment times N. -/
theorem principal (hGRH : rightNonvanishing) {N δ : ℝ}
    (hN : 1≤N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    (∑' n : ℕ, c chi n * weight δ (((n+1:ℕ):ℝ)/N)) =
      kernel N δ 1-(∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*kernel N δ r.val) +
      (1/(2*Real.pi):ℝ) • (∫ t : ℝ, G₁ (s (1/4) t)*kernel N δ (s (1/4) t)) := by
  have hNp : 0<N := by linarith
  obtain ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hSep,hGap,hSinside,hSZ,hOrd,hres⟩ :=
    GBLinnikSelbergMellinRect.principal hGRH hNp hδ₀ hδ₁
  obtain ⟨A,hA,hAb⟩ := exists_linear (q:=1) (c:=32/15) (D:=14) (by norm_num) (by norm_num)
  have hH (n : ℕ) (t : ℝ) (ht : t∈({lo n,hi n}:Set ℝ)) (σ : ℝ) (hs : σ∈Icc (1/4:ℝ) 2) :
      ‖-logDeriv F₁ (s σ t)+1/(s σ t-1)‖ ≤ A*(1+|t|) := by
    obtain ⟨hd,hd'⟩ := gap_range (q:=1) (c:=32/15) (by norm_num) t
    have hg : 1≤|t| ∧ ∀ r : NontrivialZero, gap 1 (32/15) t≤|t-r.val.im| := by
      rcases (Set.mem_insert_iff.mp ht) with h|h
      · subst t
        exact ⟨by linarith [(hSep n).1,neg_abs_le (lo n)], (hGap n).1⟩
      · rw [Set.mem_singleton_iff] at h
        subst t
        exact ⟨(hSep n).2.trans (le_abs_self _), (hGap n).2⟩
    apply (GBLinnikSelbergHorizontalActual.principal_left_norm hGRH σ t
      (gap 1 (32/15) t) hs hg.1 hd hd' hg.2).trans (hAb t)
  have hRight (t : ℝ) : -logDeriv F₁ (s 2 t)+1/(s 2 t-1) = -logDeriv chi.LFunction (s 2 t) := by
    have hs : s 2 t≠1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [re_s,one_re] at h'
      norm_num at h'
    have hL : chi.LFunction (s 2 t)≠0 := chi.LFunction_ne_zero_of_one_le_re
      (Or.inr hs) (by rw [re_s]; norm_num)
    rw [F₁_log_zeta hs hL]
    abel
  have hLeft := GBLinnikSelbergQuarterActual.principal_integrable hGRH hNp hδ₀ hδ₁
  have e := exact_shift chi hN hδ₀ hδ₁ (a:=1/4) (b:=2) (by norm_num) (by norm_num) (by norm_num)
    F₁ 1 (F₁_entire.mono (subset_univ _)) F₁_1 lo hi hlo hhi hloabs hhiabs hSign S _
    hSZ hSinside hOrd hres hRight hA hH (by simpa only [G₁,kernel,mul_assoc,quarter_point_eq] using hLeft)
  have hh (r : NontrivialZero) : analyticOrderNatAt F₁ r.val = analyticOrderNatAt riemannZeta r.val :=
    F₁_order r.property.2.1 r.property.2.2
  simpa only [one_mul,hh,G₁] using e

end GBLinnikSelbergMellinActualShift
#print axioms GBLinnikSelbergMellinActualShift.nonprincipal
#print axioms GBLinnikSelbergMellinActualShift.principal
