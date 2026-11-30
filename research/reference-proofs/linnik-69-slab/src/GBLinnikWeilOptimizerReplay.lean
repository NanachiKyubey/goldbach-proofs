import GBLinnikWeilOptimizer
import GBLinnikWeilTanhCertificate
namespace GBLinnikWeilOptimizerReplay
open GBLinnikWeilOptimizer GBLinnikWeilJointShape GBLinnikWeilEndpoint
open GBLinnikWeilTanhCertificate

def arg (T u : ℚ) : ℚ × ℚ :=
  let i := GBLinnikWeilAtanCertificate.bounds
    GBLinnikWeilAtanCertificate.piLo GBLinnikWeilAtanCertificate.piHi 20 u
  (T*i.1,T*i.2)
def expLo (T u : ℚ) : ℚ :=
  (GBLinnikWeilExpCertificate.bounds (-2*(arg T u).2) 24 6).1
def expHi (T u : ℚ) : ℚ :=
  (GBLinnikWeilExpCertificate.bounds (-2*(arg T u).1) 24 6).2
def lo (T u : ℚ) : ℚ :=
  2*T*((1-expHi T u)/(1+expHi T u))-u
def hi (T u : ℚ) : ℚ :=
  2*T*((1-expLo T u)/(1+expLo T u))-u

theorem arg_spec {T u : ℚ} (hT : 0 ≤ T) (hu : 0 ≤ u) :
    ((arg T u).1:ℝ) ≤ (T:ℝ)*Real.arctan (u:ℝ) ∧
      (T:ℝ)*Real.arctan (u:ℝ) ≤ ((arg T u).2:ℝ) := by
  have h := GBLinnikWeilAtanCertificate.grid_point_bound (x:=u) hu 20 le_rfl le_rfl
  have ht : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  simpa only [arg,Rat.cast_mul] using And.intro (mul_le_mul_of_nonneg_left h.1 ht)
    (mul_le_mul_of_nonneg_left h.2 ht)

theorem sign_cert {T u : ℚ} (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hA : |-2*(arg T u).1| ≤ 6) (hB : |-2*(arg T u).2| ≤ 6)
    (hL : 0 ≤ expLo T u) :
    (lo T u:ℝ) ≤ F (T:ℝ) (u:ℝ) ∧
      F (T:ℝ) (u:ℝ) ≤ (hi T u:ℝ) := by
  have h := arg_spec hT hu
  have hh := (GBLinnikWeilExpCertificate.bounds_spec
    (m:=6) (n:=24) (by decide) hA (by decide)).2
  have hl := (GBLinnikWeilExpCertificate.bounds_spec
    (m:=6) (n:=24) (by decide) hB (by decide)).1
  simp only [Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat] at hh hl
  have ht : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  have hL' : 0 ≤ (expLo T u:ℝ) := by exact_mod_cast hL
  have hs := sign_box (u:=(u:ℝ)) ht h.1 h.2 hL' hl hh
  simpa only [F,lo,hi,expHi,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,
    Rat.cast_ofNat] using hs

def T0 : ℚ := 51/50
def left : ℚ := 157477/100000
def right : ℚ := 78739/50000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem left_sign : 0 ≤ F (T0:ℝ) (left:ℝ) := by
  have h := (sign_cert (T:=T0) (u:=left)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  have hl : 0 ≤ lo T0 left := by decide +kernel
  exact (by exact_mod_cast hl : (0:ℝ) ≤ (lo T0 left:ℝ)).trans h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem right_sign : F (T0:ℝ) (right:ℝ) ≤ 0 := by
  have h := (sign_cert (T:=T0) (u:=right)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  have hr : hi T0 right ≤ 0 := by decide +kernel
  exact h.trans (by exact_mod_cast hr)

theorem actual_grid_point {U : ℝ} (hU : (right:ℝ) ≤ U) :
    ∃ u ∈ Set.Icc (left:ℝ) (right:ℝ), maxJoint U (T0:ℝ) = joint (T0:ℝ) u :=
  maximizing_bracket (by norm_num [T0]) (by norm_num [left]) (by norm_num [left,right])
    hU left_sign (Or.inr ⟨by norm_num [right],right_sign⟩)

#print axioms actual_grid_point
#print axioms left_sign
#print axioms right_sign
end GBLinnikWeilOptimizerReplay
