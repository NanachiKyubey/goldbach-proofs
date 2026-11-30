import GBLinnikMajorAnalyticPoissonWindows
import GBLinnikE2WindowCover

open MeasureTheory Real Complex Set
noncomputable section
namespace GBLinnikE2ActualCover
open GBLinnikE2WindowCover GBLinnikE2Mass
open GBLinnikMajorAnalyticPoissonWindows GBLinnikMajorAnalyticPoissonActual
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowFrozen

def B (U : ℝ) : ℝ := Real.log (1+U^2)/2

lemma endpoint {U : ℝ} (hU : 60≤U) :
    2≤B U ∧ U≤Real.exp (B U) ∧ Real.exp (B U)≤1.01*U := by
  have hU₀ : 0≤U := by linarith
  have hE₀ := Real.exp_pos (B U)
  have hE : (Real.exp (B U))^2 = 1+U^2 := by
    unfold B
    rw [← Real.exp_nat_mul]
    have hh : (↑(2:ℕ):ℝ) * (Real.log (1+U^2)/2) = Real.log (1+U^2) := by push_cast; ring
    rw [hh, Real.exp_log (by positivity)]
  have h1 : U≤Real.exp (B U) := by
    by_contra! hn
    have hsq := (pow_lt_pow_left₀ hn hE₀.le (by decide : (2:ℕ) ≠ 0))
    nlinarith
  have h2 : Real.exp (B U)≤1.01*U := by
    by_contra! hn
    have hsq := (pow_lt_pow_left₀ hn (by positivity : 0≤1.01*U) (by decide : (2:ℕ) ≠ 0))
    have hh := pow_le_pow_left₀ (by norm_num : 0≤(60:ℝ)) hU 2
    nlinarith
  have heHi : Real.exp 1 ≤ (2.719:ℝ) := GBLinnikE2Scalar.e1_bounds.2
  have hE2 : Real.exp 2 ≤ U := by
    rw [show (2:ℝ) = (2:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le heHi 2).trans (by linarith)
  exact ⟨Real.exp_le_exp.mp (hE2.trans h1),h1,h2⟩

set_option maxHeartbeats 900000 in
theorem nonprincipal_cover {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {U : ℝ} (hU : 60≤U) :
    let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
    let F := fun x => ∑' i : Repeated χ, c i * amp ε (γ i) x * phase (-γ i) x
    IntervalIntegrable (fun t => ‖F t‖^2) volume 1 (B U) ∧
      (∫ t in 1..B U, ‖F t‖^2) ≤ 22.5*U*(D q U 0)^2 := by
  intro γ F
  obtain ⟨hb,hUb,hUb'⟩ := endpoint hU
  have hb1 : 1 ≤ B U := by linarith
  have hWin (a : ℝ) (ha : 1≤a) (ha' : a≤max 1 (B U-1)) :
      IntervalIntegrable (fun t => ‖F t‖^2) volume a (a+1) ∧
      (∫ t in a..a+1, ‖F t‖^2) ≤ 14*(D q U 0)^2*Real.exp a/mass (Real.exp a) := by
    have hab : a+1 ≤ B U := by
      rw [max_eq_right (by linarith : 1 ≤ B U-1)] at ha'
      linarith
    have hw := nonprincipal_unit_bound χ hχ hp hGRH ε hε c hc hU ha hab
    have hA : a≤a+1 := by linarith
    have hi := (memLp_two_iff_integrable_sq_norm hw.1.aestronglyMeasurable).mp hw.1
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mpr hi,?_⟩
    have hscale : 14*scale a (D q U 0) = 14*(D q U 0)^2*Real.exp a/mass (Real.exp a) := by
      change 14*((D _ U _)^2*Real.exp a/mass (Real.exp a)) = _
      ring
    exact hw.2.trans_eq hscale
  have hI := cover_integrable hb1 (fun t => ‖F t‖^2) (fun a h1 h2 => (hWin a h1 h2).1)
  rw [max_eq_left (by linarith : 2 ≤ B U)] at hI
  exact ⟨hI, cover_bound_local hb1 hU hUb hUb' (fun t => ‖F t‖^2) (fun _ => sq_nonneg _) hWin⟩

set_option maxHeartbeats 900000 in
theorem principal_cover (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {U : ℝ} (hU : 60≤U) :
    let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
    let F := fun x => ∑' i : RepeatedXi, c i * amp ε (γ i) x * phase (-γ i) x
    IntervalIntegrable (fun t => ‖F t‖^2) volume 1 (B U) ∧
      (∫ t in 1..B U, ‖F t‖^2) ≤ 22.5*U*(D 1 U (32/15))^2 := by
  intro γ F
  obtain ⟨hb,hUb,hUb'⟩ := endpoint hU
  have hb1 : 1 ≤ B U := by linarith
  have hWin (a : ℝ) (ha : 1≤a) (ha' : a≤max 1 (B U-1)) :
      IntervalIntegrable (fun t => ‖F t‖^2) volume a (a+1) ∧
      (∫ t in a..a+1, ‖F t‖^2) ≤ 14*(D 1 U (32/15))^2*Real.exp a/mass (Real.exp a) := by
    have hab : a+1 ≤ B U := by
      rw [max_eq_right (by linarith : 1 ≤ B U-1)] at ha'
      linarith
    have hw := principal_unit_bound hGRH ε hε c hc hU ha hab
    have hA : a≤a+1 := by linarith
    have hi := (memLp_two_iff_integrable_sq_norm hw.1.aestronglyMeasurable).mp hw.1
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mpr hi,?_⟩
    have hscale : 14*scale a (D 1 U (32/15)) = 14*(D 1 U (32/15))^2*Real.exp a/mass (Real.exp a) := by
      change 14*((D _ U _)^2*Real.exp a/mass (Real.exp a)) = _
      ring
    exact hw.2.trans_eq hscale
  have hI := cover_integrable hb1 (fun t => ‖F t‖^2) (fun a h1 h2 => (hWin a h1 h2).1)
  rw [max_eq_left (by linarith : 2 ≤ B U)] at hI
  exact ⟨hI, cover_bound_local hb1 hU hUb hUb' (fun t => ‖F t‖^2) (fun _ => sq_nonneg _) hWin⟩

#print axioms nonprincipal_cover
#print axioms principal_cover
end GBLinnikE2ActualCover
