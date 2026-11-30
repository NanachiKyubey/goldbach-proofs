import GBLinnikE2Jacobian

open MeasureTheory Real Complex Set
noncomputable section
namespace GBLinnikE2Tail
open GBLinnikE2ActualCover GBLinnikE2Jacobian GBLinnikE2WindowBudget
open GBLinnikMajorAnalyticPoissonActual
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowFrozen

def tail (U : ℝ) (F : ℝ → ℂ) : ℝ :=
  (∫ x in invB 1..U, Real.exp (-B x)*‖F (B x)‖^2)/(2*Real.pi)

lemma tail_raw {U D0 : ℝ} (hU : 60≤U) (F : ℝ → ℂ)
    (hi : IntervalIntegrable (fun t => ‖F t‖^2) volume 1 (B U))
    (hBd : (∫ t in 1..B U, ‖F t‖^2) ≤ 22.5*U*D0^2) :
    tail U F ≤ (1.076/(2*Real.pi))*(22.5*U*D0^2) := by
  unfold tail
  have hj := tail_jacobian hU (fun t => ‖F t‖^2) (fun _ => sq_nonneg _) hi
  calc
    _ ≤ (1.076*(22.5*U*D0^2))/(2*Real.pi) :=
      div_le_div_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left hBd (by norm_num))) (by positivity)
    _ = _ := by ring

lemma tail_scaled {q : ℕ} [NeZero q] {U c : ℝ}
    (hU : 60≤U) (hc : 0≤c) (hc' : c≤32/15)
    (F : ℝ → ℂ)
    (hi : IntervalIntegrable (fun t => ‖F t‖^2) volume 1 (B U))
    (hBd : (∫ t in 1..B U, ‖F t‖^2) ≤ 22.5*U*(D q U c)^2) :
    (21/10)*tail U F ≤ 15*U*(D q U 0)^2 := by
  have hD := six_le_D (q:=q) hU hc
  have hD0 := six_le_D (q:=q) (c:=0) hU (by norm_num)
  have hx : D q U c ≤ (61/45)*D q U 0 := by
    apply le_trans _ (principal_offset (L:=D q U 0) hD0 hc')
    unfold D
    ring_nf
    linarith
  have hpow := pow_le_pow_left₀ (show 0≤D q U c by linarith) hx 2
  have hU0 : 0≤U := by linarith
  calc
    _ ≤ (21/10:ℝ)*((1.076/(2*Real.pi))*(22.5*U*(D q U c)^2)) :=
      mul_le_mul_of_nonneg_left (tail_raw hU F hi hBd) (by norm_num)
    _ ≤ (21/10:ℝ)*((1.076/(2*Real.pi))*(22.5*U*(((61/45)*D q U 0)^2))) := by
      gcongr
    _ = ((21/10:ℝ)*22.5*(61/45)^2*(1.076/(2*Real.pi)))*(U*(D q U 0)^2) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right normalized_tail_prefactor (by positivity : 0≤U*(D q U 0)^2)
      simpa only [mul_assoc] using hh

theorem nonprincipal_tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (ε : ℝ) (hε : |ε|≤1)
    (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖≤1) {U : ℝ} (hU : 60≤U) :
    let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
    let F := fun x => ∑' i : Repeated χ, c i * amp ε (γ i) x * phase (-γ i) x
    (21/10)*tail U F ≤ 15*U*(D q U 0)^2 := by
  intro γ F
  have h := nonprincipal_cover χ hχ hp hGRH ε hε c hc hU
  exact tail_scaled (q:=q) (c:=0) hU (by norm_num) (by norm_num) F h.1 h.2

theorem principal_tail (hGRH : rightNonvanishing) (ε : ℝ) (hε : |ε|≤1)
    (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖≤1) {U : ℝ} (hU : 60≤U) :
    let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
    let F := fun x => ∑' i : RepeatedXi, c i * amp ε (γ i) x * phase (-γ i) x
    (21/10)*tail U F ≤ 15*U*(D 1 U 0)^2 := by
  intro γ F
  have h := principal_cover hGRH ε hε c hc hU
  exact tail_scaled (q:=1) (c:=32/15) hU (by norm_num) le_rfl F h.1 h.2

#print axioms nonprincipal_tail
#print axioms principal_tail
end GBLinnikE2Tail
