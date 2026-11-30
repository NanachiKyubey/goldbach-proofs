import GBLinnikDir6ShortCore
import GBLinnikForwardScheduleUpper
import GBLinnikForwardTerminal
namespace GBLinnikDir6ShortCore
set_option maxHeartbeats 0
open Finset GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6 (OscSpec readSpec)

def fastMoment (L M K : ℕ) (w : List ℕ) : ℕ :=
  let R := M-12+1
  (parentTable 4096 R 1 (term w)
    (forwardFast 2048 R scale K 1 (ws L w) (uniformMass 4096 R (2^48)))).sum

set_option maxRecDepth 200000 in
theorem moment_of_fast {L M K U : ℕ} {q : Fin 4} {w : List ℕ} (hl : w.length=4096)
    (hU : fastMoment L M K w ≤ U*scale*scale) :
    (∑ k ∈ range (2^12), guardedSchedule
        (runRows 12 M K 1 ((cs L (tiltOf q) w).map (fun e v => (readSpec e v:ℝ)/scale)))
        (fun v => (2:ℝ)*readSpec (last (tiltOf q) w) v) (runInit 12 k)) / (4096*scale) ≤ (U:ℝ) := by
  let d := scale
  let Z := 2^48
  let R := M-12+1
  let init := uniformMass 4096 R Z
  let P := fun (v : RunState) => if v∈initSet 12 then Z else 0
  let T := forwardFast 2048 R d K 1 (ws L w) init
  have hWs : ∀ v∈ws L w,v.length=4096 := len_ws L hl
  have hTerm : (term w).length=4096 := by simp [term,hl]
  have hT (v : RunState) (hv : v∈runSet 12 R) :
      T.lookup (2^(11+1)) v = forwardNat d (runSet 12 R) (runRows 12 M K 1 ((cs L (tiltOf q) w).map readSpec)) P v := by
    rw [←read_rows L (tiltOf q) w]
    exact forwardFast_get (B:=11) (M:=M) (K:=K) (d:=d) 1 _ init hWs
      (uniformMass_shape _ _ _) P (fun a ha => uniformMass_lookup 12 R Z ha) (mem_runSet.mp hv)
  have hDot : ((∑ v∈runSet 12 R,
      forwardNat d (runSet 12 R) (runRows 12 M K 1 ((cs L (tiltOf q) w).map readSpec)) P v
        * (2*readSpec (last (tiltOf q) w) v) : ℕ)) = fastMoment L M K w := by
    change _ = (parentTable (2^(11+1)) R 1 (term w) T).sum
    rw [←terminal_fast_eq (B:=11) (u:=T) (w:=term w)
      (forwardFast_shape _ _ hWs (uniformMass_shape _ _ _)) hTerm]
    exact sum_congr rfl (fun v hv => by rw [hT v hv,term_get]; rfl)
  have h := sum_guardedSchedule_forwardUpper
    (B:=12) (M:=M) (K:=K) (s:=1) (d:=d) (Z:=Z)
    (by decide) (by decide) ((cs L (tiltOf q) w).map readSpec)
    (fun v => 2*readSpec (last (tiltOf q) w) v) P (uniform_initial_scale (by decide))
  rw [hDot] at h
  simp only [List.map_map,Function.comp_def,Nat.cast_mul,Nat.cast_ofNat] at h
  have h0 : (0:ℝ)<4096*scale := by norm_num [scale]
  refine ((div_le_div_of_nonneg_right h h0.le).trans ?_)
  have hUc : (fastMoment L M K w:ℝ) ≤ (U:ℝ)*scale*scale := by exact_mod_cast hU
  apply (div_le_iff₀ h0).2
  apply (div_le_iff₀ (by norm_num [Z] : (0:ℝ)<Z)).2
  convert hUc using 1
  norm_num [scale,Z]
  ring

end GBLinnikDir6ShortCore

