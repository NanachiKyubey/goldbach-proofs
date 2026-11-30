import GBLinnikShortQ4MicroPure
import GBLinnikShortQ4W1
import GBLinnikShortQ4Prefix10Check1
import GBLinnikShortQ4Prefix10Check2
import GBLinnikShortQ4Prefix10Check3
import GBLinnikShortQ4Prefix10Check4
import GBLinnikShortQ4Prefix10Check5
import GBLinnikShortQ4Prefix10Check6
import GBLinnikShortQ4Prefix10Num71
import GBLinnikShortQ4Prefix10Num72
import GBLinnikShortQ4Prefix10Num73
import GBLinnikShortQ4Prefix10Num74
import GBLinnikShortQ4Prefix10Num75
namespace GBLinnikShortQ4Core.Prefix10
open GBLinnikShortQ4Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem check (j : Fin 5) : fastMoment (71+j.val) 35 38 GBLinnikShortQ4Weights.w1 ≤ momentCap (71+j.val) (1:Fin 3)*scale*scale := by
  have hw : GBLinnikShortQ4Weights.w1.length=2048 := W_len w1_checked
  have hroot : Fast.shaped 2048 25 (rootMass 35) := uniformMass_shape _ _ _
  have h1 : Fast.shaped 2048 25 (embed c13) := by unfold Fast.shaped; decide +kernel
  have h2 : Fast.shaped 2048 25 (embed c25) := by unfold Fast.shaped; decide +kernel
  have h3 : Fast.shaped 2048 25 (embed c37) := by unfold Fast.shaped; decide +kernel
  have h4 : Fast.shaped 2048 25 (embed c49) := by unfold Fast.shaped; decide +kernel
  have h5 : Fast.shaped 2048 25 (embed c61) := by unfold Fast.shaped; decide +kernel
  have h6 : Fast.shaped 2048 25 (embed c70) := by unfold Fast.shaped; decide +kernel
  have d1 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1) (rootMass 35)).dom (embed c13) :=
    checked_direct (len_seed hw) hroot (kernel_seed (M:=35) (K:=38) GBLinnikShortQ4Weights.w1 c13 check1)
  have p1 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1 ++ hotRows GBLinnikShortQ4Weights.w1 0) (rootMass 35 )).dom (embed c13) := by simpa only [hotRows,List.replicate_zero,List.append_nil] using d1
  have d2 : (ff 35 38 13 (hotRows GBLinnikShortQ4Weights.w1 12) (embed c13)).dom (embed c25) :=
    checked_direct (len_hot 12 hw) h1 (kernel_hot (M:=35) (K:=38) (s:=13) (n:=12) GBLinnikShortQ4Weights.w1 c13 c25 check2)
  have p2 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1 ++ hotRows GBLinnikShortQ4Weights.w1 12) (rootMass 35 )).dom (embed c25) := extend_hot (n:=0) (m:=12) hw h1 p1 d2
  have d3 : (ff 35 38 25 (hotRows GBLinnikShortQ4Weights.w1 12) (embed c25)).dom (embed c37) :=
    checked_direct (len_hot 12 hw) h2 (kernel_hot (M:=35) (K:=38) (s:=25) (n:=12) GBLinnikShortQ4Weights.w1 c25 c37 check3)
  have p3 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1 ++ hotRows GBLinnikShortQ4Weights.w1 24) (rootMass 35 )).dom (embed c37) := extend_hot (n:=12) (m:=12) hw h2 p2 d3
  have d4 : (ff 35 38 37 (hotRows GBLinnikShortQ4Weights.w1 12) (embed c37)).dom (embed c49) :=
    checked_direct (len_hot 12 hw) h3 (kernel_hot (M:=35) (K:=38) (s:=37) (n:=12) GBLinnikShortQ4Weights.w1 c37 c49 check4)
  have p4 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1 ++ hotRows GBLinnikShortQ4Weights.w1 36) (rootMass 35 )).dom (embed c49) := extend_hot (n:=24) (m:=12) hw h3 p3 d4
  have d5 : (ff 35 38 49 (hotRows GBLinnikShortQ4Weights.w1 12) (embed c49)).dom (embed c61) :=
    checked_direct (len_hot 12 hw) h4 (kernel_hot (M:=35) (K:=38) (s:=49) (n:=12) GBLinnikShortQ4Weights.w1 c49 c61 check5)
  have p5 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1 ++ hotRows GBLinnikShortQ4Weights.w1 48) (rootMass 35 )).dom (embed c61) := extend_hot (n:=36) (m:=12) hw h4 p4 d5
  have d6 : (ff 35 38 61 (hotRows GBLinnikShortQ4Weights.w1 9) (embed c61)).dom (embed c70) :=
    checked_direct (len_hot 9 hw) h5 (kernel_hot (M:=35) (K:=38) (s:=61) (n:=9) GBLinnikShortQ4Weights.w1 c61 c70 check6)
  have p6 : (ff 35 38 1 (seedRows GBLinnikShortQ4Weights.w1 ++ hotRows GBLinnikShortQ4Weights.w1 57) (rootMass 35 )).dom (embed c70) := extend_hot (n:=48) (m:=9) hw h5 p5 d6
  have hNum : smallMomentD 71 (71+j.val) 35 38 GBLinnikShortQ4Weights.w1 (embed c70) ≤ momentCap (71+j.val) (1:Fin 3)*scale*scale := by
    fin_cases j
    · have h := num71
      rw [kernel_terminal 71 71 35 38 GBLinnikShortQ4Weights.w1 c70] at h
      exact h
    · have h := num72
      rw [kernel_terminal 71 72 35 38 GBLinnikShortQ4Weights.w1 c70] at h
      exact h
    · have h := num73
      rw [kernel_terminal 71 73 35 38 GBLinnikShortQ4Weights.w1 c70] at h
      exact h
    · have h := num74
      rw [kernel_terminal 71 74 35 38 GBLinnikShortQ4Weights.w1 c70] at h
      exact h
    · have h := num75
      rw [kernel_terminal 71 75 35 38 GBLinnikShortQ4Weights.w1 c70] at h
      exact h
  rw [smallMomentD_eq hw h6] at hNum
  exact (fastMoment_le_after_head (by decide : 14≤71) (by omega : 71≤71+j.val) hw h6 p6).trans hNum
end GBLinnikShortQ4Core.Prefix10
