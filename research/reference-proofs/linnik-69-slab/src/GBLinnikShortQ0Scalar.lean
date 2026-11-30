import GBLinnikTransferAxisWeightGen
import Mathlib.Analysis.SpecialFunctions.Exp

namespace GBLinnikShortQ0Scalar
open GBLinnikTransfer Finset
noncomputable section

def baseLo (x : ℚ) : ℚ :=
  ((⌊axisExpPoly (x/256)*10^16⌋:ℤ):ℚ)/10^16

def expLo (x : ℚ) : ℚ := (baseLo x)^256

theorem baseLo_le (x : ℚ) : baseLo x ≤ axisExpPoly (x/256) := by
  unfold baseLo
  apply (div_le_iff₀ (by positivity : (0:ℚ)<10^16)).2
  simpa using Int.floor_le (axisExpPoly (x/256)*10^16)

theorem baseLo_nonneg {x : ℚ} (hx : 0≤x) : 0≤baseLo x := by
  unfold baseLo
  apply div_nonneg _ (by positivity)
  have h : 0≤axisExpPoly (x/256) := by
    unfold axisExpPoly
    have hx' : (0:ℚ)≤x/256 := by positivity
    positivity
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg h (by positivity))

theorem expLo_sound {x : ℚ} (hx : 0≤x) : (expLo x:ℝ) ≤ Real.exp (x:ℝ) := by
  have hx' : (0:ℝ)≤(x:ℝ)/256 := by
    have hz : (0:ℝ)≤x := by exact_mod_cast hx
    positivity
  have hh := Real.sum_le_exp_of_nonneg hx' 24
  have hpoly : (axisExpPoly (x/256):ℝ) ≤ Real.exp ((x:ℝ)/256) := by
    unfold axisExpPoly
    push_cast
    exact hh
  have hbase : (baseLo x:ℝ) ≤ (axisExpPoly (x/256):ℝ) := by exact_mod_cast baseLo_le x
  have h0 : 0≤(baseLo x:ℝ) := by exact_mod_cast baseLo_nonneg hx
  have hp := pow_le_pow_left₀ h0 (hbase.trans hpoly) 256
  rw [←Real.exp_nat_mul] at hp
  have he : (256:ℝ)*((x:ℝ)/256)=(x:ℝ) := by ring
  simp only [Nat.cast_ofNat,he] at hp
  unfold expLo
  rw [Rat.cast_pow]
  exact hp

set_option maxRecDepth 8000 in
theorem cap_chernoff {x u ε : ℚ} (hx : 0≤x) (he : 0≤ε)
    (h : u≤ε*expLo x) :
    (u:ℝ)*Real.exp (-(x:ℝ))≤(ε:ℝ) := by
  have hh : (u:ℝ)≤(ε:ℝ)*(expLo x:ℝ) := by exact_mod_cast h
  have hh0 : 0≤(ε:ℝ) := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right (hh.trans
    (mul_le_mul_of_nonneg_left (expLo_sound hx) hh0)) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

#print axioms cap_chernoff
end
end GBLinnikShortQ0Scalar
