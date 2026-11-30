import GBLinnikMajorAnalyticCompactNonPrincipal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Real Finset
noncomputable section
namespace GBLinnikAngularRotationCert

/-- General stable approximate complex rotation. Controls accumulating absolute
rounding errors with only an exact unit modulus for the target multiplier. -/
theorem rotation_error (z : ℕ → ℂ) {v w : ℂ} {δ eps : ℝ} {Q : ℕ}
    (hv : ‖v‖=1) (hδ : 0≤δ) (heps : 0≤eps)
    (hvApprox : ‖w-v‖≤δ) (hInit : z 0=1)
    (hStep : ∀ k<Q, ‖z (k+1) - z k*w‖≤eps)
    (hSmall : (Q:ℝ)*(2*δ+eps)≤1) :
    ∀ k≤Q, ‖z k-v^k‖ ≤ (k:ℝ)*(2*δ+eps) := by
  intro k
  induction k with
  | zero => simp [hInit]
  | succ k ih =>
    intro hq
    have hk : k≤Q := by omega
    have herr := ih hk
    have hδeps : 0≤2*δ+eps := by positivity
    have h1 : (k:ℝ)*(2*δ+eps)≤1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδeps).trans hSmall
    have hV : ‖v^k‖=1 := by rw [norm_pow,hv,one_pow]
    have hZ : ‖z k‖≤2 := by
      have hh := norm_add_le (z k-v^k) (v^k)
      rw [sub_add_cancel,hV] at hh
      linarith only [hh,herr,h1]
    have hb := mul_le_mul hZ hvApprox (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
    have hS := hStep k (by omega)
    rw [pow_succ]
    calc
      _ ≤ ‖z (k+1)-z k*w‖+‖z k*(w-v) + (z k-v^k)*v‖ := by
        have he : z (k+1)-v^k*v = (z (k+1)-z k*w)+(z k*(w-v)+(z k-v^k)*v) := by ring
        rw [he]
        exact norm_add_le _ _
      _ ≤ ‖z (k+1)-z k*w‖+(‖z k*(w-v)‖+‖(z k-v^k)*v‖) :=
        add_le_add_right (norm_add_le _ _) _
      _ ≤ _ := by
        rw [norm_mul,norm_mul,hv,mul_one,Nat.cast_succ]
        linarith only [hb,hS,herr]

/-- A common pointwise direction enclosure transports through any nonnegative
normalized weighting, in particular Fejér-3. -/
theorem weighted_error {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (ha : ∀ i∈I, 0≤a i) (hs : ∑ i ∈ I, a i = 1)
    (g g' : ι → ℂ) {E : ℝ} (hE : ∀ i ∈ I, ‖g i-g' i‖≤E) :
    ‖(∑ i ∈ I, (a i:ℂ)*g i)-(∑ i ∈ I, (a i:ℂ)*g' i)‖≤E := by
  rw [← sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, a i*E := by
      exact sum_le_sum fun i hi => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i hi)]
        exact mul_le_mul_of_nonneg_left (hE i hi) (ha i hi)
    _ = E := by rw [← sum_mul,hs,one_mul]

#print axioms rotation_error
#print axioms weighted_error
end GBLinnikAngularRotationCert
