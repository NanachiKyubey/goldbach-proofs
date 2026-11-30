import GBLinnikShortQ2Core
import GBLinnikForwardScheduleUpper
import GBLinnikForwardTerminal
namespace GBLinnikShortQ2Core
open Finset GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6 (OscSpec readSpec)

def fastMoment (L M K : ℕ) (w : List ℕ) : ℕ :=
  let R := M-10+1
  (parentTable 1024 R 1 (term w)
    (forwardFast 512 R scale K 1 (ws L w) (uniformMass 1024 R (2^50)))).sum

set_option maxRecDepth 10000 in
theorem moment_of_fast {L M K U : ℕ} {q : Fin 3} {w : List ℕ} (hl : w.length=1024)
    (hU : fastMoment L M K w ≤ U*scale*scale) :
    (∑ k ∈ range (2^10), guardedSchedule
        (runRows 10 M K 1 ((cs L (tiltOf q) w).map (fun e v => (readSpec e v:ℝ)/scale)))
        (fun v => (2:ℝ)*readSpec (last (tiltOf q) w) v) (runInit 10 k)) / (1024*scale) ≤ (U:ℝ) := by
  let d := scale
  let Z := 2^50
  let R := M-10+1
  let init := uniformMass 1024 R Z
  let P := fun (v : RunState) => if v∈initSet 10 then Z else 0
  let T := forwardFast 512 R d K 1 (ws L w) init
  have hWs : ∀ v∈ws L w,v.length=1024 := len_ws L hl
  have hTerm : (term w).length=1024 := by simp [term,hl]
  have hT (v : RunState) (hv : v∈runSet 10 R) :
      T.lookup (2^(9+1)) v = forwardNat d (runSet 10 R) (runRows 10 M K 1 ((cs L (tiltOf q) w).map readSpec)) P v := by
    rw [←read_rows L (tiltOf q) w]
    exact forwardFast_get (B:=9) (M:=M) (K:=K) (d:=d) 1 _ init hWs
      (uniformMass_shape _ _ _) P (fun a ha => uniformMass_lookup 10 R Z ha) (mem_runSet.mp hv)
  have hDot : ((∑ v∈runSet 10 R,
      forwardNat d (runSet 10 R) (runRows 10 M K 1 ((cs L (tiltOf q) w).map readSpec)) P v
        * (2*readSpec (last (tiltOf q) w) v) : ℕ)) = fastMoment L M K w := by
    change _ = (parentTable (2^(9+1)) R 1 (term w) T).sum
    rw [←terminal_fast_eq (B:=9) (u:=T) (w:=term w)
      (forwardFast_shape _ _ hWs (uniformMass_shape _ _ _)) hTerm]
    exact sum_congr rfl (fun v hv => by rw [hT v hv,term_get]; rfl)
  have h := sum_guardedSchedule_forwardUpper
    (B:=10) (M:=M) (K:=K) (s:=1) (d:=d) (Z:=Z)
    (by decide) (by decide) ((cs L (tiltOf q) w).map readSpec)
    (fun v => 2*readSpec (last (tiltOf q) w) v) P (uniform_initial_scale (by decide))
  rw [hDot] at h
  simp only [List.map_map,Function.comp_def,Nat.cast_mul,Nat.cast_ofNat] at h
  have h0 : (0:ℝ)<1024*scale := by norm_num [scale]
  refine ((div_le_div_of_nonneg_right h h0.le).trans ?_)
  have hUc : (fastMoment L M K w:ℝ) ≤ (U:ℝ)*scale*scale := by exact_mod_cast hU
  apply (div_le_iff₀ h0).2
  apply (div_le_iff₀ (by norm_num [Z] : (0:ℝ)<Z)).2
  convert hUc using 1
  norm_num [scale,Z]
  ring

end GBLinnikShortQ2Core

