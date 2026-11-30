import GBLinnikSelbergAPExplicit
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Finset
noncomputable section
namespace GBLinnikSelbergAPCutoffCaps
open GBLinnikSelbergAPExplicit GBLinnikMajorAnalyticRowsRepeated

structure Row where
  z : ℕ
  b : ℕ
  mant : ℕ
  cap : ℚ
deriving DecidableEq

def rows : List Row :=
  [⟨12000,29,103536,347/10⟩,⟨18000,30,104301,36⟩,⟨24000,31,103536,3692/100⟩,
    ⟨32000,32,102776,3783/100⟩,⟨44000,33,102416,3885/100⟩,
    ⟨60000,34,101951,3984/100⟩,⟨90000,35,102704,4114/100⟩,
    ⟨140000,36,103934,4256/100⟩,⟨220000,38,100848,44⟩]

def Good (r : Row) : Prop :=
  0<r.z ∧ 0<r.mant ∧
    (13/2:ℚ)*(r.z:ℚ)^2 ≤ (2:ℚ)^r.b * ((r.mant:ℚ)/100000)^16 ∧
    (8/5:ℚ)*((r.b:ℚ)*(693147181/10^9)+16*((r.mant:ℚ)/100000-1)+1)+1/40≤r.cap ∧
    (8/5:ℚ)*(13/2-1+1+32/15)+1/40≤r.cap

instance (r : Row) : Decidable (Good r) := by unfold Good; infer_instance

theorem checked : ∀ r ∈ rows, Good r := by decide +kernel

theorem zero_cap_add {r : Row} (hr : r ∈ rows) {q : ℕ} [NeZero q] (hq : q≤r.z^2) :
    Czero q + 1/40 ≤ (r.cap:ℝ) := by
  obtain ⟨hz,hm,hpow,hcap,hmin⟩ := checked r hr
  have hqP : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hMR : (0:ℝ)<r.mant := by exact_mod_cast hm
  have hcast := (Rat.cast_le (K:=ℝ)).mpr hpow
  push_cast at hcast
  have hA : (q:ℝ)*(5/2+4) ≤ (2:ℝ)^r.b*((r.mant:ℝ)/100000)^16 := by
    have hq' : (q:ℝ)≤(r.z:ℝ)^2 := by exact_mod_cast hq
    calc
      _ ≤ (13/2:ℝ)*(r.z:ℝ)^2 := by linarith
      _ ≤ _ := hcast
  have hL := Real.log_le_log (show 0<(q:ℝ)*(5/2+4) by positivity) hA
  rw [Real.log_mul (show (2:ℝ)^r.b≠0 by positivity) (show ((r.mant:ℝ)/100000)^16≠0 by positivity), Real.log_pow,Real.log_pow] at hL
  norm_num only [Nat.cast_ofNat] at hL
  have hB := mul_le_mul_of_nonneg_left
    (show Real.log 2≤(693147181/10^9:ℝ) by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) r.b)
  have hM := Real.log_le_sub_one_of_pos (show (0:ℝ)<r.mant/100000 by positivity)
  have hce := (Rat.cast_le (K:=ℝ)).mpr hcap
  push_cast at hce
  have hpn := (Rat.cast_le (K:=ℝ)).mpr hmin
  push_cast at hpn
  have hζ := Real.log_le_sub_one_of_pos (show (0:ℝ)<13/2 by norm_num)
  unfold Czero rowBudget
  simp only [abs_of_nonneg (show (0:ℝ)≤5/2 by norm_num),Nat.cast_one,one_mul]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤8/5)]
  rw [← max_add_add_right,show (5/2+4:ℝ)=13/2 by norm_num]
  apply max_le
  · linarith only [hL,hB,hM,hce]
  · linarith only [hζ,hpn]

end GBLinnikSelbergAPCutoffCaps
#print axioms GBLinnikSelbergAPCutoffCaps.zero_cap_add
