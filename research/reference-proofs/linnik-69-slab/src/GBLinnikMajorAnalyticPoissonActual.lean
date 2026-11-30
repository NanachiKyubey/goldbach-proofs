import GBLinnikMajorAnalyticPoissonWeighted
import GBLinnikE2MassCertified

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticPoissonActual
open GBLinnikMajorAnalyticPoissonMoments GBLinnikMajorAnalyticPoissonWeighted
open GBLinnikMajorAnalyticRowsRepeated
noncomputable section

def D (q : ℕ) (U c : ℝ) := Real.log ((q:ℝ)*U)+2+c

lemma six_le_D {q : ℕ} [NeZero q] {U c : ℝ} (hU : 60≤U) (hc : 0≤c) :
    6 ≤ D q U c := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hU' : 0≤U := by linarith
  have he : Real.exp 1 ≤ (11:ℝ)/4 := by linarith [Real.exp_one_lt_d9]
  have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
  have h₀ : Real.exp 4 = (Real.exp 1)^4 := by
    norm_num [← Real.exp_nat_mul]
  rw [← h₀] at h4
  norm_num at h4
  have he' : Real.exp 4 ≤ (q:ℝ)*U := by
    calc
      _ ≤ U := by linarith
      _ ≤ _ := le_mul_of_one_le_left hU' hq
  have hl := Real.log_le_log (Real.exp_pos 4) he'
  rw [Real.log_exp] at hl
  unfold D
  linarith

lemma D_upper {q : ℕ} [NeZero q] {U c v : ℝ} (hU : 60≤U)
    (hv : v ≤ Real.log (1+U^2)/2) :
    rowBudget q (Real.exp v)+c ≤ D q U c := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hp : 0 < Real.exp v := Real.exp_pos _
  have he : Real.exp 1 ≥ 2 := Real.exp_one_gt_two.le
  have hU' : 0≤U := by linarith
  have hsq : (Real.exp v)^2 ≤ 1+U^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (show 0 < 1+U^2 by positivity),Real.exp_le_exp]
    push_cast
    linarith
  have hb : Real.exp v ≤ U+1 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h (show 0 < Real.exp v+U+1 by positivity)
    nlinarith only [hh,hsq,hU']
  have hbound : Real.exp v+4 ≤ Real.exp 1*U := by
    have := mul_le_mul_of_nonneg_right he hU'
    linarith
  have hlog := Real.log_le_log (show 0 < (q:ℝ)*(Real.exp v+4) by positivity)
    (mul_le_mul_of_nonneg_left hbound hq.le)
  rw [show (q:ℝ)*(Real.exp 1*U) = ((q:ℝ)*U)*Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hlog
  unfold rowBudget D
  rw [abs_of_pos hp]
  linarith

lemma row_normalized {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {q : ℕ} [NeZero q] {U c v : ℝ} (hU : 60≤U) (hc : 0≤c)
    (hv₀ : 1≤v) (hv : v ≤ Real.log (1+U^2)/2)
    (hr : ∀ t, ∑ i ∈ S, K (t-γ i) ≤ rowBudget q t+c) :
    (2*Real.pi*∑ i ∈ S, (rowBudget q (γ i)+c)*f 0 (γ i/(Real.exp v))) ≤
      ((21:ℝ)/20)*(D q U c)^2*Real.exp v / mass (Real.exp v) ∧
    (2*Real.pi*(269/250:ℝ)^2*∑ i ∈ S, (rowBudget q (γ i)+c)*f 2 (γ i/(Real.exp v))) ≤
      ((3:ℝ)/4)*(D q U c)^2*Real.exp v / mass (Real.exp v) := by
  let T := Real.exp v
  let dL := D q U c
  have hL := six_le_D (q:=q) hU hc
  have hh : ∀ t, rowBudget q t+c ≤ dL+1/5*(t/T)^2 := by
    intro t
    have h1 := log_row_quad (q:=q) (Real.exp_pos v) t c
    have h2 := D_upper (q:=q) (c:=c) hU hv
    change rowBudget q t+c ≤ (D q U c)+1/5*(t/T)^2
    linarith
  have hm_eq : mass T = GBLinnikE2Mass.mass T := rfl
  have hm : 0 < mass T := by
    rw [hm_eq]
    have h := GBLinnikE2MassCertified.mass_ge_small (T:=T) (Real.exp_le_exp.mpr hv₀)
    linarith
  have h0 := weighted_explicit S γ (fun t => rowBudget q t+c) (n:=0) (Or.inl rfl)
    (T:=T) (Real.exp_pos v) (L:=dL) (d:=1/5) (by dsimp [dL]; linarith) (by norm_num) hh hr
  have h2 := weighted_explicit S γ (fun t => rowBudget q t+c) (n:=2) (Or.inr rfl)
    (T:=T) (Real.exp_pos v) (L:=dL) (d:=1/5) (by dsimp [dL]; linarith) (by norm_num) hh hr
  norm_num [J,Nat.factorial] at h0 h2
  have hA : dL^2+2*dL*(1/5)*(1/2)+(1/5)^2*(3/2) ≤ (21/20:ℝ)*dL^2 := by
    have hx : 6≤dL := hL
    nlinarith only [sq_nonneg (dL-6), hx]
  have hB : (269/250:ℝ)^2*(dL^2*(1/2)+2*dL*(1/5)*(3/2)+(1/5)^2*(45/4)) ≤
      (3/4:ℝ)*dL^2 := by
    have hx : 6≤dL := hL
    nlinarith only [sq_nonneg (dL-6), hx]
  try norm_num at hA
  constructor
  · rw [le_div_iff₀ hm]
    have h := h0.trans (mul_le_mul_of_nonneg_left hA (Real.exp_pos v).le)
    change _ ≤ 21/20*dL^2*T
    convert h using 1 <;> ring
  · rw [le_div_iff₀ hm]
    have h := (mul_le_mul_of_nonneg_left h2 (show 0≤(269/250:ℝ)^2 by positivity)).trans
      (show (269/250:ℝ)^2*(T*(dL^2*(1/2)+2*dL*(1/5)*(3/2)+9/20)) ≤
        T*((3/4:ℝ)*dL^2) by
          rw [← mul_assoc,mul_comm ((269/250:ℝ)^2) T,mul_assoc]
          norm_num at hB
          convert mul_le_mul_of_nonneg_left hB (Real.exp_pos v).le using 1 <;> first | (norm_num; exact Or.inl rfl) | norm_num)
    change _ ≤ 3/4*dL^2*T
    convert h using 1 <;> ring

open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticPrincipalBudget
open scoped ComplexOrder

lemma split_E_moments {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (w : ℝ → ℝ) (v : ℝ) :
    (∑ i ∈ S, w (γ i)*(2*Real.pi*Real.exp (-2*|γ i| *Real.exp (-v)))) =
      2*Real.pi*(∑ i ∈ S, w (γ i)*f 0 (γ i/Real.exp v)) ∧
    (∑ i ∈ S, w (γ i)*((2*Real.pi*Real.exp (-2*|γ i| *Real.exp (-v))) *
          ((269/250:ℝ)*Real.exp (-v)*|γ i|)^2)) =
      (2*Real.pi*(269/250:ℝ)^2)*(∑ i ∈ S, w (γ i)*f 2 (γ i/Real.exp v)) := by
  try norm_num at hA
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [f,abs_div,abs_of_pos (Real.exp_pos _),Real.exp_neg,div_eq_mul_inv]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [f,abs_div,abs_of_pos (Real.exp_pos _),Real.exp_neg,div_eq_mul_inv]
    ring

theorem nonprincipal_E_bounds {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (S : Finset (Repeated χ)) {U v : ℝ} (hU : 60≤U)
    (hv₀ : 1≤v) (hv : v ≤ Real.log (1+U^2)/2) :
    GBLinnikMajorAnalyticActualWindow.E₀ S v ≤
      21/20*(D q U 0)^2*Real.exp v / mass (Real.exp v) ∧
    GBLinnikMajorAnalyticActualWindow.E₁ S v ≤
      3/4*(D q U 0)^2*Real.exp v / mass (Real.exp v) := by
  let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
  have hh := row_normalized S γ (q:=q) (c:=0) hU (by norm_num) hv₀ hv
    (fun t => by simpa only [K,γ,GBLinnikMajorAnalyticActualWindow.ordinate,add_zero]
      using primitive_finite_budget χ hχ hp hGRH t S)
  have hsplit := split_E_moments S γ (rowBudget q) v
  simp only [add_zero] at hh
  unfold GBLinnikMajorAnalyticActualWindow.E₀ GBLinnikMajorAnalyticActualWindow.E₁
  rw [hsplit.1,hsplit.2]
  exact hh

theorem principal_E_bounds (hGRH : rightNonvanishing) (S : Finset RepeatedXi)
    {U v : ℝ} (hU : 60≤U) (hv₀ : 1≤v) (hv : v ≤ Real.log (1+U^2)/2) :
    GBLinnikMajorAnalyticPrincipalWindow.E₀ S v ≤
      21/20*(D 1 U (32/15))^2*Real.exp v / mass (Real.exp v) ∧
    GBLinnikMajorAnalyticPrincipalWindow.E₁ S v ≤
      3/4*(D 1 U (32/15))^2*Real.exp v / mass (Real.exp v) := by
  let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
  have hh := row_normalized S γ (q:=1) (c:=32/15) hU (by norm_num) hv₀ hv
    (fun t => by simpa only [K,γ,GBLinnikMajorAnalyticPrincipalWindow.ordinate]
      using principal_finite_budget hGRH t S)
  have hsplit := split_E_moments S γ (fun t => rowBudget 1 t+32/15) v
  unfold GBLinnikMajorAnalyticPrincipalWindow.E₀ GBLinnikMajorAnalyticPrincipalWindow.E₁
  rw [hsplit.1,hsplit.2]
  exact hh

end
end GBLinnikMajorAnalyticPoissonActual
#print axioms GBLinnikMajorAnalyticPoissonActual.nonprincipal_E_bounds
#print axioms GBLinnikMajorAnalyticPoissonActual.principal_E_bounds
