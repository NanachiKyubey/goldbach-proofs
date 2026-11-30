import GBLinnikOctantCache2048
import GBLinnikShortQ5Core
namespace GBLinnikShortQ5Weights
open GBLinnikGateFree GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikShortQ5Core GBLinnikOctantCache2048
theorem W_len {f : ℕ→ℕ} {w : List ℕ} (hw : (List.range 2048).map f=w) : w.length=2048 :=
  (congrArg List.length hw).symm.trans (by rw [List.length_map,List.length_range])

theorem W_cap (k : Fin 4) {w : List ℕ}
    (hw : (List.range 2048).map (octantWeightUsing a b (tiltOf k/3) 256 T) = w) :
    cap 10 a b (tiltOf k/3) w := by
  intro j x hx hy
  norm_num only [show (2:ℝ)^(10+1)=2048 by norm_num] at hx hy
  have hP (k : ℕ) : FP.gridPhase (8*256) k = 2*Real.pi*((k:ℝ)/2048) := by
    unfold FP.gridPhase
    norm_num
    ring
  have ha : FP.gridPhase (8*256) j.val ≤ 2*Real.pi*x := by
    rw [hP]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hb : 2*Real.pi*x ≤ FP.gridPhase (8*256) (j.val+1) := by
    rw [hP,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hh := octantWeightUsing_sound a b (t:=tiltOf k/3) (by norm_num [a,b]) (by exact div_nonneg (le_of_lt (tiltOf_pos k)) (by norm_num))
    (by
      have h : ∀ k : Fin 4, tiltOf k/3≤16 := by decide +kernel
      exact h k)
    (by decide : 0<256) (show j.val<8*256 from j.isLt) T_exact ha hb
  have hlookup : octantWeightUsing a b (tiltOf k/3) 256 T j.val = readPow w j :=
    read_range_cache (show j.val<2048 from j.isLt) _ _ hw
  change osc a b (tiltOf k/3) x/2 ≤ (octantWeightUsing a b (tiltOf k/3) 256 T j.val:ℝ)/scale at hh
  rw [hlookup] at hh
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hh

end GBLinnikShortQ5Weights


