import GBLinnikShortQ4Core
import GBLinnikForwardScheduleUpper
import GBLinnikForwardTerminal
namespace GBLinnikShortQ4Core
open Finset GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6 (OscSpec readSpec)

def fastMoment (L M K : ℕ) (w : List ℕ) : ℕ :=
  let R := M-11+1
  (parentTable 2048 R 1 (term w)
    (forwardFast 1024 R scale K 1 (ws L w) (uniformMass 2048 R (2^49)))).sum

set_option maxRecDepth 40000 in
theorem moment_of_fast {L M K U : ℕ} {q : Fin 3} {w : List ℕ} (hl : w.length=2048)
    (hU : fastMoment L M K w ≤ U*scale*scale) :
    (∑ k ∈ range (2^11), guardedSchedule
        (runRows 11 M K 1 ((cs L (tiltOf q) w).map (fun e v => (readSpec e v:ℝ)/scale)))
        (fun v => (2:ℝ)*readSpec (last (tiltOf q) w) v) (runInit 11 k)) / (2048*scale) ≤ (U:ℝ) := by
  let d := scale
  let Z := 2^49
  let R := M-11+1
  let init := uniformMass 2048 R Z
  let P := fun (v : RunState) => if v∈initSet 11 then Z else 0
  let T := forwardFast 1024 R d K 1 (ws L w) init
  have hWs : ∀ v∈ws L w,v.length=2048 := len_ws L hl
  have hTerm : (term w).length=2048 := by simp [term,hl]
  have hT (v : RunState) (hv : v∈runSet 11 R) :
      T.lookup (2^(10+1)) v = forwardNat d (runSet 11 R) (runRows 11 M K 1 ((cs L (tiltOf q) w).map readSpec)) P v := by
    rw [←read_rows L (tiltOf q) w]
    exact forwardFast_get (B:=10) (M:=M) (K:=K) (d:=d) 1 _ init hWs
      (uniformMass_shape _ _ _) P (fun a ha => uniformMass_lookup 11 R Z ha) (mem_runSet.mp hv)
  have hDot : ((∑ v∈runSet 11 R,
      forwardNat d (runSet 11 R) (runRows 11 M K 1 ((cs L (tiltOf q) w).map readSpec)) P v
        * (2*readSpec (last (tiltOf q) w) v) : ℕ)) = fastMoment L M K w := by
    change _ = (parentTable (2^(10+1)) R 1 (term w) T).sum
    rw [←terminal_fast_eq (B:=10) (u:=T) (w:=term w)
      (forwardFast_shape _ _ hWs (uniformMass_shape _ _ _)) hTerm]
    exact sum_congr rfl (fun v hv => by rw [hT v hv,term_get]; rfl)
  have h := sum_guardedSchedule_forwardUpper
    (B:=11) (M:=M) (K:=K) (s:=1) (d:=d) (Z:=Z)
    (by decide) (by decide) ((cs L (tiltOf q) w).map readSpec)
    (fun v => 2*readSpec (last (tiltOf q) w) v) P (uniform_initial_scale (by decide))
  rw [hDot] at h
  simp only [List.map_map,Function.comp_def,Nat.cast_mul,Nat.cast_ofNat] at h
  have hz : (0:ℝ) < Z := by norm_num [Z]
  have h0 : (0:ℝ) < 2048*scale := by norm_num [scale]
  refine ((div_le_div_of_nonneg_right h h0.le).trans ?_)
  have hUc : (fastMoment L M K w:ℝ) ≤ (U:ℝ)*scale*scale := by exact_mod_cast hU
  calc
    _ ≤ (((U:ℝ)*scale*scale)/(Z:ℝ))/(2048*scale) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hUc hz.le) h0.le
    _ = (U:ℝ) := by
      norm_num [scale,Z]
      ring

end GBLinnikShortQ4Core

