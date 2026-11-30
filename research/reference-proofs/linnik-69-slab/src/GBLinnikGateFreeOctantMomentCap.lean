import GBLinnikGateFreeOctantGrid
import GBLinnikGateFreeMomentGeneral

namespace GBLinnikGateFree
open Octant GBLinnikPureDir7

theorem cap_of_octant {B : ℕ} {p q a : ℚ} {w : List ℕ} {O : ℕ}
    (hO : 0<O) (he : 8*O=2^(B+1))
    (hpq : (p:ℝ)^2+(q:ℝ)^2=1) (ha0 : 0≤a) (ha1 : a≤16)
    {T : ℕ → Bounds × Bounds} (hT : ∀ j≤O, T j = baseBounds O j)
    (hCell : ∀ j : Fin (2^(B+1)), octantWeightUsing p q a O T j.val ≤ readPow w j) :
    cap B p q a w := by
  intro j x hx hy
  have hj : j.val < 8*O := by rw [he]; exact j.isLt
  have hl : FP.gridPhase (8*O) j.val ≤ 2*Real.pi*x := by
    rw [he]
    unfold FP.gridPhase
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hu : 2*Real.pi*x ≤ FP.gridPhase (8*O) (j.val+1) := by
    rw [he]
    unfold FP.gridPhase
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h := octantWeightUsing_sound p q hpq ha0 ha1 hO hj hT hl hu
  have hR : (octantWeightUsing p q a O T j.val:ℝ) ≤ (readPow w j:ℝ) := by exact_mod_cast hCell j
  have he' : FP.compactScale = scale := rfl
  rw [he'] at h
  have h' := h.trans (div_le_div_of_nonneg_right hR (by unfold scale; positivity))
  have eq0 : osc p q a x = Real.exp ((a:ℝ)*FP.dirProj (p:ℝ) (q:ℝ) (2*Real.pi*x)) := rfl
  rw [eq0]
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp h'

end GBLinnikGateFree
#print axioms GBLinnikGateFree.cap_of_octant
