import GBLinnikShortQ4MicroPure
import GBLinnikShortQ4W0
import GBLinnikShortQ4Prefix01Check1
import GBLinnikShortQ4Prefix01Check2
import GBLinnikShortQ4Prefix01Check3
import GBLinnikShortQ4Prefix01Check4
import GBLinnikShortQ4Prefix01Check5
import GBLinnikShortQ4Prefix01Check6
import GBLinnikShortQ4Prefix01Num76
import GBLinnikShortQ4Prefix01Num77
import GBLinnikShortQ4Prefix01Num78
import GBLinnikShortQ4Prefix01Num79
import GBLinnikShortQ4Prefix01Num80
import GBLinnikShortQ4Prefix01Num81
import GBLinnikShortQ4Prefix01Num82
import GBLinnikShortQ4Prefix01Num83
import GBLinnikShortQ4Prefix01Num84
import GBLinnikShortQ4Prefix01Num85
namespace GBLinnikShortQ4Core.Prefix01
open GBLinnikShortQ4Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem check (j : Fin 10) : fastMoment (76+j.val) 40 37 GBLinnikShortQ4Weights.w0 ≤ momentCap (76+j.val) (0:Fin 3)*scale*scale := by
  have hw : GBLinnikShortQ4Weights.w0.length=2048 := W_len w0_checked
  have hroot : Fast.shaped 2048 30 (rootMass 40) := uniformMass_shape _ _ _
  have h1 : Fast.shaped 2048 30 (embed c13) := by unfold Fast.shaped; decide +kernel
  have h2 : Fast.shaped 2048 30 (embed c25) := by unfold Fast.shaped; decide +kernel
  have h3 : Fast.shaped 2048 30 (embed c37) := by unfold Fast.shaped; decide +kernel
  have h4 : Fast.shaped 2048 30 (embed c49) := by unfold Fast.shaped; decide +kernel
  have h5 : Fast.shaped 2048 30 (embed c61) := by unfold Fast.shaped; decide +kernel
  have h6 : Fast.shaped 2048 30 (embed c75) := by unfold Fast.shaped; decide +kernel
  have d1 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0) (rootMass 40)).dom (embed c13) :=
    checked_direct (len_seed hw) hroot (kernel_seed (M:=40) (K:=37) GBLinnikShortQ4Weights.w0 c13 check1)
  have p1 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0 ++ hotRows GBLinnikShortQ4Weights.w0 0) (rootMass 40 )).dom (embed c13) := by simpa only [hotRows,List.replicate_zero,List.append_nil] using d1
  have d2 : (ff 40 37 13 (hotRows GBLinnikShortQ4Weights.w0 12) (embed c13)).dom (embed c25) :=
    checked_direct (len_hot 12 hw) h1 (kernel_hot (M:=40) (K:=37) (s:=13) (n:=12) GBLinnikShortQ4Weights.w0 c13 c25 check2)
  have p2 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0 ++ hotRows GBLinnikShortQ4Weights.w0 12) (rootMass 40 )).dom (embed c25) := extend_hot (n:=0) (m:=12) hw h1 p1 d2
  have d3 : (ff 40 37 25 (hotRows GBLinnikShortQ4Weights.w0 12) (embed c25)).dom (embed c37) :=
    checked_direct (len_hot 12 hw) h2 (kernel_hot (M:=40) (K:=37) (s:=25) (n:=12) GBLinnikShortQ4Weights.w0 c25 c37 check3)
  have p3 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0 ++ hotRows GBLinnikShortQ4Weights.w0 24) (rootMass 40 )).dom (embed c37) := extend_hot (n:=12) (m:=12) hw h2 p2 d3
  have d4 : (ff 40 37 37 (hotRows GBLinnikShortQ4Weights.w0 12) (embed c37)).dom (embed c49) :=
    checked_direct (len_hot 12 hw) h3 (kernel_hot (M:=40) (K:=37) (s:=37) (n:=12) GBLinnikShortQ4Weights.w0 c37 c49 check4)
  have p4 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0 ++ hotRows GBLinnikShortQ4Weights.w0 36) (rootMass 40 )).dom (embed c49) := extend_hot (n:=24) (m:=12) hw h3 p3 d4
  have d5 : (ff 40 37 49 (hotRows GBLinnikShortQ4Weights.w0 12) (embed c49)).dom (embed c61) :=
    checked_direct (len_hot 12 hw) h4 (kernel_hot (M:=40) (K:=37) (s:=49) (n:=12) GBLinnikShortQ4Weights.w0 c49 c61 check5)
  have p5 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0 ++ hotRows GBLinnikShortQ4Weights.w0 48) (rootMass 40 )).dom (embed c61) := extend_hot (n:=36) (m:=12) hw h4 p4 d5
  have d6 : (ff 40 37 61 (hotRows GBLinnikShortQ4Weights.w0 14) (embed c61)).dom (embed c75) :=
    checked_direct (len_hot 14 hw) h5 (kernel_hot (M:=40) (K:=37) (s:=61) (n:=14) GBLinnikShortQ4Weights.w0 c61 c75 check6)
  have p6 : (ff 40 37 1 (seedRows GBLinnikShortQ4Weights.w0 ++ hotRows GBLinnikShortQ4Weights.w0 62) (rootMass 40 )).dom (embed c75) := extend_hot (n:=48) (m:=14) hw h5 p5 d6
  have hNum : smallMomentD 76 (76+j.val) 40 37 GBLinnikShortQ4Weights.w0 (embed c75) ≤ momentCap (76+j.val) (0:Fin 3)*scale*scale := by
    fin_cases j
    · have h := num76
      rw [kernel_terminal 76 76 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num77
      rw [kernel_terminal 76 77 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num78
      rw [kernel_terminal 76 78 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num79
      rw [kernel_terminal 76 79 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num80
      rw [kernel_terminal 76 80 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num81
      rw [kernel_terminal 76 81 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num82
      rw [kernel_terminal 76 82 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num83
      rw [kernel_terminal 76 83 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num84
      rw [kernel_terminal 76 84 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
    · have h := num85
      rw [kernel_terminal 76 85 40 37 GBLinnikShortQ4Weights.w0 c75] at h
      exact h
  rw [smallMomentD_eq hw h6] at hNum
  exact (fastMoment_le_after_head (by decide : 14≤76) (by omega : 76≤76+j.val) hw h6 p6).trans hNum
end GBLinnikShortQ4Core.Prefix01
