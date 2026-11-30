import GBLinnikGateFreeOctantGrid
import GBLinnikHighAxisShared

namespace GBLinnikHighAxisOctant
open GBLinnikGateFree GBLinnikGateFree.Octant GBLinnikPureDir7

set_option maxHeartbeats 2000000 in
theorem cap_of_octant {B O : ℕ} {p q t : ℚ} {w : List ℕ}
    {T : ℕ → Bounds × Bounds} (hO : 0<O) (hN : 8*O=2^(B+1))
    (hpq : (p:ℝ)^2+(q:ℝ)^2=1) (ht : 0≤t) (ht' : t≤16)
    (hT : ∀ j≤O, T j = baseBounds O j)
    (hW : ∀ j : Fin (2^(B+1)), octantWeightUsing p q t O T j.val ≤ readRaw w j) :
    cap B p q t w := by
  intro j x hx hx'
  have hc := congrArg (fun n : ℕ => (n:ℝ)) hN
  push_cast at hc
  have hL : FP.gridPhase (8*O) j.val ≤ 2*Real.pi*x := by
    unfold FP.gridPhase
    push_cast
    rw [hc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hU : 2*Real.pi*x ≤ FP.gridPhase (8*O) (j.val+1) := by
    unfold FP.gridPhase
    push_cast
    rw [hc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx' (by positivity)
  have hj : j.val<8*O := by rw [hN]; exact j.isLt
  have b := octantWeightUsing_sound p q hpq ht ht' hO hj hT hL hU
  have hw' : (octantWeightUsing p q t O T j.val:ℝ) ≤ readRaw w j := by exact_mod_cast hW j
  have hh : osc p q t x / 2 ≤ (readPow w j:ℝ)/scale := by
    change Real.exp ((t:ℝ)*FP.dirProj (p:ℝ) (q:ℝ) (2*Real.pi*x))/2 ≤
      (readRaw w j:ℝ)/FP.compactScale
    exact b.trans (div_le_div_of_nonneg_right hw' (by unfold FP.compactScale; positivity))
  calc
    _ ≤ ((readPow w j:ℝ)/scale)*2 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hh
    _ = _ := mul_comm _ _

#print axioms cap_of_octant
end GBLinnikHighAxisOctant
