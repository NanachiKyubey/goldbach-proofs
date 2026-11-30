import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Finset
namespace GBLinnikMajorAnalyticGammaLogTelescope
noncomputable section

def D (t x : ℝ) := Real.log (1+t^2/x^2)

lemma D_deriv (t : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (D t) (-2*t^2/(x*(x^2+t^2))) x := by
  unfold D
  have hp : x^2≠0 := by positivity
  have h := ((hasDerivAt_id x).pow 2).inv (by simpa using hp)
  have h' := (h.const_mul (t^2)).const_add 1
  have hpos : 0 < 1+t^2*(x^2)⁻¹ := by positivity
  have hlog := h'.log (by simpa using hpos.ne')
  convert hlog using 1
  · funext y
    simp [div_eq_mul_inv]
  · simp
    field_simp

/-- Euler-product logarithms are convex as functions of their positive real
denominators; this gives a telescoping power of the ordinate. -/
theorem D_convex (t : ℝ) : ConvexOn ℝ (Set.Ioi 0) (D t) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
  · intro x hx
    exact (D_deriv t hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    exact (D_deriv t hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    change 0<x at hx
    change 0<y at hy
    rw [(D_deriv t hx).deriv,(D_deriv t hy).deriv]
    have hX : 0<x*(x^2+t^2) := by positivity
    have h := mul_le_mul hxy (add_le_add (pow_le_pow_left₀ hx.le hxy 2) (le_refl (t^2)))
      (by positivity : 0≤x^2+t^2) hy.le
    have hU := div_le_div_of_nonneg_left (show 0≤2*t^2 by positivity) hX h
    simpa only [← neg_div,← neg_mul] using neg_le_neg hU

lemma quarter_drop (t x : ℝ) (hx : 0<x) :
    (D t x-D t (x+1))/4 ≤ D t x-D t (x+1/4) := by
  have HH : ∀ ⦃u : ℝ⦄, u∈Set.Ioi (0:ℝ) → ∀ ⦃v : ℝ⦄, v∈Set.Ioi (0:ℝ) →
      ∀ ⦃a b : ℝ⦄, 0≤a → 0≤b → a+b=1 →
        D t (a•u+b•v) ≤ a•D t u+b•D t v := (D_convex t).2
  have hh := HH (show x∈Set.Ioi 0 from hx) (show x+1∈Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (by positivity))
    (a:=(3/4:ℝ)) (b:=(1/4:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (3/4:ℝ)*x+1/4*(x+1)=x+1/4 by ring] at hh
  linarith

theorem finite_drop (t : ℝ) (N : ℕ) :
    (D t (1/4)-D t ((N:ℝ)+1/4))/4 ≤
      ∑ j ∈ range N, (D t ((j:ℝ)+1/4)-D t ((j:ℝ)+1/2)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h := quarter_drop t ((n:ℝ)+1/4) (by positivity)
    rw [show (n:ℝ)+1/4+1=(n:ℝ)+1+1/4 by ring,
      show (n:ℝ)+1/4+1/4=(n:ℝ)+1/2 by ring] at h
    linarith only [ih,h]

end
end GBLinnikMajorAnalyticGammaLogTelescope
#print axioms GBLinnikMajorAnalyticGammaLogTelescope.finite_drop
