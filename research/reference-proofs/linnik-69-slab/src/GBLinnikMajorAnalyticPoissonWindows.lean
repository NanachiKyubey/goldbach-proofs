import GBLinnikMajorAnalyticPoissonActual
import GBLinnikMajorAnalyticInfinitePrincipal
import GBLinnikMajorAnalyticInfiniteWindow
import GBLinnikE2WindowBudget

open MeasureTheory Set Finset Complex
namespace GBLinnikMajorAnalyticPoissonWindows
open GBLinnikMajorAnalyticPoissonMoments
  GBLinnikMajorAnalyticPoissonActual
  GBLinnikMajorAnalyticRowsRepeated
  GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticWindow
  GBLinnikMajorAnalyticAmplitude
  GBLinnikMajorAnalyticWindowFrozen
  GBLinnikMajorAnalyticPrincipalBudget
noncomputable section

def scale (a D : ℝ) := D^2*Real.exp a / mass (Real.exp a)

lemma mpos {a : ℝ} (ha : 1≤a) : 0 < mass (Real.exp a) := by
  have h := GBLinnikE2MassCertified.mass_ge_small (Real.exp_le_exp.mpr ha)
  change 0.18 ≤ mass (Real.exp a) at h
  linarith

lemma scale_nonneg {a : ℝ} (ha : 1≤a) (D : ℝ) : 0≤scale a D := by
  unfold scale
  positivity [mpos ha]

lemma derivative_envelope {a v A : ℝ} (ha : 1≤a) (hv : a≤v) :
    (3/4:ℝ)*A^2*Real.exp v / mass (Real.exp v) ≤
      ((3/4:ℝ)*Real.exp 1 * scale a A)*Real.exp (v-(a+1)) := by
  have hm : mass (Real.exp a) ≤ mass (Real.exp v) :=
    GBLinnikE2Mass.mass_mono (Real.exp_pos a) (Real.exp_le_exp.mpr hv)
  calc
    _ ≤ (3/4:ℝ)*A^2*Real.exp v / mass (Real.exp a) :=
      div_le_div_of_nonneg_left (by positivity) (mpos ha) hm
    _ = _ := by
      unfold scale
      have he : Real.exp 1*Real.exp a*Real.exp (v-(a+1)) = Real.exp v := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      rw [show (3/4:ℝ)*A^2*Real.exp v = (3/4)*A^2*(Real.exp 1*Real.exp a*Real.exp (v-(a+1))) by rw [he]]
      ring

lemma bound_l2_sq {a A : ℝ} (ha : 1≤a) (F : ℝ → ℂ)
    (h : l2 (volume.restrict (Ioc a (a+1))) (fun t => ‖F t‖) ≤
      Real.sqrt (Real.exp 1*((21/20:ℝ)*scale a A)) +
      Real.sqrt (Real.exp 1*(((3/4:ℝ)*Real.exp 1)*scale a A)) *
        (2*(1-Real.exp (-(1:ℝ)/2)))) :
    (∫ t in a..a+1, ‖F t‖^2) ≤ 14*scale a A := by
  let s := scale a A
  let C := Real.sqrt (21/20:ℝ) +
    2*(1-Real.exp (-(1:ℝ)/2))*Real.sqrt ((3/4:ℝ)*Real.exp 1)
  have hs : 0≤s := scale_nonneg ha _
  have hfactor : Real.exp 1*C^2≤14 := GBLinnikE2WindowBudget.unit_factor
  have hEq : Real.sqrt (Real.exp 1*((21/20:ℝ)*s)) +
      Real.sqrt (Real.exp 1*(((3/4:ℝ)*Real.exp 1)*s)) *
        (2*(1-Real.exp (-(1:ℝ)/2))) =
      Real.sqrt (Real.exp 1)*Real.sqrt s*C := by
    simp only [Real.sqrt_mul (Real.exp_pos 1).le,
      Real.sqrt_mul (show (0:ℝ)≤21/20 by norm_num),
      Real.sqrt_mul (show (0:ℝ)≤(3/4)*Real.exp 1 by positivity)]
    unfold C
    ring
  change l2 (volume.restrict (Ioc a (a+1))) (fun t => ‖F t‖) ≤
    Real.sqrt (Real.exp 1*((21/20:ℝ)*s)) +
    Real.sqrt (Real.exp 1*(((3/4:ℝ)*Real.exp 1)*s)) *
        (2*(1-Real.exp (-(1:ℝ)/2))) at h
  rw [hEq] at h
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  unfold l2 at hSq
  rw [Real.sq_sqrt (integral_nonneg (fun t => sq_nonneg ‖F t‖)),
    mul_pow,mul_pow,Real.sq_sqrt (Real.exp_pos 1).le,Real.sq_sqrt hs] at hSq
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc
    _ ≤ Real.exp 1*s*C^2 := hSq
    _ = s*(Real.exp 1*C^2) := by ring
    _ ≤ _ := by simpa [s,mul_comm] using mul_le_mul_of_nonneg_left hfactor hs

theorem nonprincipal_unit_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {U a : ℝ} (hU : 60≤U) (ha : 1≤a) (ha' : a+1 ≤ Real.log (1+U^2)/2) :
    let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
    let F := fun x => ∑' i : Repeated χ, c i * amp ε (γ i) x * phase (-γ i) x
    MemLp F 2 (volume.restrict (Ioc a (a+1))) ∧
      (∫ t in a..a+1, ‖F t‖^2) ≤ 14*scale a (D q U 0) := by
  intro γ F
  let A := D q U 0
  let M0 := (21/20:ℝ)*scale a A
  let M1 := ((3/4:ℝ)*Real.exp 1)*scale a A
  have hm1 : 0≤M1 := by dsimp [M1]; positivity [scale_nonneg ha A]
  have h0 (S : Finset (Repeated χ)) : GBLinnikMajorAnalyticActualWindow.E₀ S a ≤ M0 := by
    have h := (nonprincipal_E_bounds χ hχ hp hGRH S hU ha (by linarith : a≤Real.log (1+U^2)/2)).1
    dsimp [M0,scale,A]
    convert h using 1 <;> ring
  have h1 (S : Finset (Repeated χ)) v (hv : v∈Ioc a (a+1)) : GBLinnikMajorAnalyticActualWindow.E₁ S v ≤ M1*Real.exp (v-(a+1)) :=
    (nonprincipal_E_bounds χ hχ hp hGRH S hU (ha.trans (mem_Ioc.mp hv).1.le)
      ((mem_Ioc.mp hv).2.trans ha')).2.trans (derivative_envelope ha (mem_Ioc.mp hv).1.le)
  have hw := GBLinnikMajorAnalyticInfiniteWindow.infinite_nonprincipal
    χ hχ hp hGRH ε hε c hc ha M0 M1 hm1 h0 h1
  exact ⟨hw.1, bound_l2_sq ha F hw.2⟩

theorem principal_unit_bound (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {U a : ℝ} (hU : 60≤U) (ha : 1≤a) (ha' : a+1 ≤ Real.log (1+U^2)/2) :
    let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
    let F := fun x => ∑' i : RepeatedXi, c i * amp ε (γ i) x * phase (-γ i) x
    MemLp F 2 (volume.restrict (Ioc a (a+1))) ∧
      (∫ t in a..a+1, ‖F t‖^2) ≤ 14*scale a (D 1 U (32/15)) := by
  intro γ F
  let A := D 1 U (32/15)
  let M0 := (21/20:ℝ)*scale a A
  let M1 := ((3/4:ℝ)*Real.exp 1)*scale a A
  have hm1 : 0≤M1 := by dsimp [M1]; positivity [scale_nonneg ha A]
  have h0 S : GBLinnikMajorAnalyticPrincipalWindow.E₀ S a ≤ M0 := by
    have h := (principal_E_bounds hGRH S hU ha (by linarith : a≤Real.log (1+U^2)/2)).1
    dsimp [M0,scale,A]
    convert h using 1 <;> ring
  have h1 S v (hv : v∈Ioc a (a+1)) : GBLinnikMajorAnalyticPrincipalWindow.E₁ S v ≤ M1*Real.exp (v-(a+1)) :=
    (principal_E_bounds hGRH S hU (ha.trans (mem_Ioc.mp hv).1.le)
      ((mem_Ioc.mp hv).2.trans ha')).2.trans (derivative_envelope ha (mem_Ioc.mp hv).1.le)
  have hw := GBLinnikMajorAnalyticInfinitePrincipal.infinite_principal
    hGRH ε hε c hc ha M0 M1 hm1 h0 h1
  exact ⟨hw.1,bound_l2_sq ha F hw.2⟩

end
end GBLinnikMajorAnalyticPoissonWindows
#print axioms GBLinnikMajorAnalyticPoissonWindows.nonprincipal_unit_bound
#print axioms GBLinnikMajorAnalyticPoissonWindows.principal_unit_bound
