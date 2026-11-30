import GBLinnikMajorAnalyticPoissonMoments
import GBLinnikMajorAnalyticPrincipalWindow
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory Finset Set
namespace GBLinnikMajorAnalyticPoissonWeighted
open GBLinnikMajorAnalyticPoissonMoments GBLinnikMajorAnalyticRowsRepeated
noncomputable section

lemma log_le_quadratic {x : ℝ} (hx : 0<x) :
    Real.log x ≤ x^2/5 := by
  have hx2 : 0 < x^2 := by positivity
  have he := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hx2 he)
  rw [Real.log_div hx2.ne' he.ne',Real.log_pow,Real.log_exp] at h
  have h' : x^2 / Real.exp 1 ≤ (2:ℝ)/5*x^2 := by
    rw [div_le_iff₀ he]
    have h5 : (1:ℝ) ≤ 2/5*Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_left h5 hx2.le]
  norm_num at h
  linarith

lemma log_row_quad {q : ℕ} [NeZero q] {T : ℝ} (hT : 0<T) (t c : ℝ) :
    rowBudget q t + c ≤ rowBudget q T + c + (1/5:ℝ)*(t/T)^2 := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hpos : 0 < (q:ℝ)*(T+4) := by positivity
  unfold rowBudget
  rw [abs_of_pos hT]
  by_cases hh : |t| ≤ T
  · have hm := Real.log_le_log (show 0 < (q:ℝ)*(|t|+4) by positivity)
      (mul_le_mul_of_nonneg_left (by linarith : |t|+4≤T+4) hq.le)
    nlinarith [sq_nonneg (t/T)]
  · have hht : T < |t| := lt_of_not_ge hh
    have ha : 0 < |t| := hT.trans hht
    have hp : (q:ℝ)*(|t|+4) ≤ ((q:ℝ)*(T+4))*(|t|/T) := by
      rw [← mul_div_assoc,le_div_iff₀ hT]
      have h := mul_le_mul_of_nonneg_left hht.le (show 0≤(q:ℝ)*4 by positivity)
      nlinarith only [h]
    have hm := Real.log_le_log (show 0 < (q:ℝ)*(|t|+4) by positivity) hp
    rw [Real.log_mul hpos.ne' (div_pos ha hT).ne'] at hm
    have hhq := log_le_quadratic (div_pos ha hT)
    have habs : |t|/T = |t/T| := by rw [abs_div,abs_of_pos hT]
    rw [habs] at hm hhq
    rw [sq_abs] at hhq
    linarith

lemma mass_nonneg (T : ℝ) : 0 ≤ mass T := by
  unfold mass
  exact div_nonneg (integral_nonneg (fun r => mul_nonneg (K_nonneg _) (Real.exp_pos _).le)) (by positivity)

def J (n : ℕ) : ℝ := (n.factorial:ℝ)/2^n

theorem weighted_explicit {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (w : ℝ → ℝ) {n : ℕ} (hn : n=0 ∨ n=2) {T : ℝ} (hT : 0<T)
    {L d : ℝ} (hL : 0≤L) (hd : 0≤d)
    (hw : ∀ t, w t ≤ L+d*(t/T)^2) (hr : ∀ t, ∑ i ∈ S, K (t-γ i) ≤ w t) :
    (2*Real.pi*mass T)*(∑ i ∈ S, w (γ i)*f n (γ i/T)) ≤
      T*(L^2*J n+2*L*d*J (n+2)+d^2*J (n+4)) := by
  have hrow t := (hr t).trans (hw t)
  have hh := row_raw_moment S γ (n:=n) (show n=0 ∨ n=2 ∨ n=4 by rcases hn with h|h <;> simp [h])
    hT L d hrow
  have hh2 := row_raw_moment S γ (n:=n+2) (show n+2=0 ∨ n+2=2 ∨ n+2=4 by rcases hn with h|h <;> simp [h])
    hT L d hrow
  have hP (t : ℝ) : (L+d*(t/T)^2)*f n (t/T) =
      L*f n (t/T) + d*f (n+2) (t/T) := by
    unfold f
    rw [pow_add,sq_abs]
    ring
  have hM : 0≤2*Real.pi*mass T := by positivity [mass_nonneg T]
  calc
    _ ≤ (2*Real.pi*mass T)*(∑ i ∈ S, (L+d*(γ i/T)^2)*f n (γ i/T)) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hw _) (f_nonneg _ _)) hM
    _ = L*((2*Real.pi*mass T)*(∑ i ∈ S, f n (γ i/T))) +
        d*((2*Real.pi*mass T)*(∑ i ∈ S, f (n+2) (γ i/T))) := by
      simp_rw [hP,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have H := add_le_add (mul_le_mul_of_nonneg_left hh hL) (mul_le_mul_of_nonneg_left hh2 hd)
      unfold J
      convert H using 1 <;> ring

end
end GBLinnikMajorAnalyticPoissonWeighted
#print axioms GBLinnikMajorAnalyticPoissonWeighted.weighted_explicit
