import GBLinnikPairKernelLink
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ3W1Complete
import GBLinnikHighQ3ScalarData
import GBLinnikHighQ3Step1_0
import GBLinnikHighQ3Step1_16
import GBLinnikHighQ3Step1_32
import GBLinnikHighQ3Step1_48
import GBLinnikHighQ3Step1_64
import GBLinnikHighQ3Step1_80
import GBLinnikHighQ3Step1_96
import GBLinnikHighQ3Step1_112
import GBLinnikHighQ3Win1_80_2
import GBLinnikHighQ3Win1_80_8
import GBLinnikHighQ3Win1_80_12
import GBLinnikHighQ3Win1_96_0
import GBLinnikHighQ3Win1_96_8
import GBLinnikHighQ3Win1_96_12
import GBLinnikHighQ3Win1_112_0
import GBLinnikHighQ3Win1_112_8
import GBLinnikHighQ3Win1_112_10
import GBLinnikHighQ3Win1_112_12
import GBLinnikHighQ3Win1_112_14
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikDir6
private theorem D1_0 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 0) v1_0 := by
  have hc := step1_0
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.start_eq, GBLinnikPairKernel.w2_eq] at hc
  exact dom_of_check hc
private theorem D1_16 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 16) v1_16 := by
  have hc := step1_16
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_0) (b:=v1_16) (start:=0) (len:=16) D1_0 hc
private theorem D1_32 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 32) v1_32 := by
  have hc := step1_32
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_16) (b:=v1_32) (start:=16) (len:=16) D1_16 hc
private theorem D1_48 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 48) v1_48 := by
  have hc := step1_48
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_32) (b:=v1_48) (start:=32) (len:=16) D1_32 hc
private theorem D1_64 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 64) v1_64 := by
  have hc := step1_64
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_48) (b:=v1_64) (start:=48) (len:=16) D1_48 hc
private theorem D1_80 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 80) v1_80 := by
  have hc := step1_80
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_64) (b:=v1_80) (start:=64) (len:=16) D1_64 hc
private theorem D1_96 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 96) v1_96 := by
  have hc := step1_96
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_80) (b:=v1_96) (start:=80) (len:=16) D1_80 hc
private theorem D1_112 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 112) v1_112 := by
  have hc := step1_112
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_96) (b:=v1_112) (start:=96) (len:=16) D1_96 hc

theorem bound1_80_2 (j : Fin 6) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (82+j.val) ≤ (win1_80_2Caps[j.val]!:ℝ) := by
  have hc := win1_80_2
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=80) (offset:=2) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_80 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_80_8 (j : Fin 4) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (88+j.val) ≤ (win1_80_8Caps[j.val]!:ℝ) := by
  have hc := win1_80_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=80) (offset:=8) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_80 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_80_12 (j : Fin 4) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (92+j.val) ≤ (win1_80_12Caps[j.val]!:ℝ) := by
  have hc := win1_80_12
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=80) (offset:=12) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_80 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_0 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (96+j.val) ≤ (win1_96_0Caps[j.val]!:ℝ) := by
  have hc := win1_96_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=0) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_8 (j : Fin 4) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (104+j.val) ≤ (win1_96_8Caps[j.val]!:ℝ) := by
  have hc := win1_96_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=8) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_12 (j : Fin 4) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (108+j.val) ≤ (win1_96_12Caps[j.val]!:ℝ) := by
  have hc := win1_96_12
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=12) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_112_0 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (112+j.val) ≤ (win1_112_0Caps[j.val]!:ℝ) := by
  have hc := win1_112_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=0) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_112_8 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (120+j.val) ≤ (win1_112_8Caps[j.val]!:ℝ) := by
  have hc := win1_112_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=8) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_112_10 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (122+j.val) ≤ (win1_112_10Caps[j.val]!:ℝ) := by
  have hc := win1_112_10
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=10) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_112_12 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (124+j.val) ≤ (win1_112_12Caps[j.val]!:ℝ) := by
  have hc := win1_112_12
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=12) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_112_14 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) (126+j.val) ≤ (win1_112_14Caps[j.val]!:ℝ) := by
  have hc := win1_112_14
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=14) (w:=W1) (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    D1_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem moment1 (L : ℕ) (h0 : 86≤L) (h1 : L≤131) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (highTilt (1:Fin 2)) (L-4) ≤ (highCap L (1:Fin 2):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 82 ≤ ((593335999273299231842373331:ℕ):ℝ)
    have hv : (0:Fin 6).val=0 := rfl
    have hc : win1_80_2Caps[0]! = 593335999273299231842373331 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_2 (0:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 83 ≤ ((1247971765543707817934053946:ℕ):ℝ)
    have hv : (1:Fin 6).val=1 := rfl
    have hc : win1_80_2Caps[1]! = 1247971765543707817934053946 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_2 (1:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 84 ≤ ((2624876891623581423466753959:ℕ):ℝ)
    have hv : (2:Fin 6).val=2 := rfl
    have hc : win1_80_2Caps[2]! = 2624876891623581423466753959 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_2 (2:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 85 ≤ ((5520942644276182995690929028:ℕ):ℝ)
    have hv : (3:Fin 6).val=3 := rfl
    have hc : win1_80_2Caps[3]! = 5520942644276182995690929028 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_2 (3:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 86 ≤ ((11612283896078378629902884959:ℕ):ℝ)
    have hv : (4:Fin 6).val=4 := rfl
    have hc : win1_80_2Caps[4]! = 11612283896078378629902884959 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_2 (4:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 87 ≤ ((24424302241783863405109113269:ℕ):ℝ)
    have hv : (5:Fin 6).val=5 := rfl
    have hc : win1_80_2Caps[5]! = 24424302241783863405109113269 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_2 (5:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 88 ≤ ((51372037984360505816990160525:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : win1_80_8Caps[0]! = 51372037984360505816990160525 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (0:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 89 ≤ ((108051681767566691276845029289:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : win1_80_8Caps[1]! = 108051681767566691276845029289 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (1:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 90 ≤ ((227266995608048025279422590067:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : win1_80_8Caps[2]! = 227266995608048025279422590067 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (2:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 91 ≤ ((478014766245992499173630589152:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : win1_80_8Caps[3]! = 478014766245992499173630589152 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (3:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 92 ≤ ((1005417300242137291976799528638:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : win1_80_12Caps[0]! = 1005417300242137291976799528638 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (0:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 93 ≤ ((2114713280472525924854100063464:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : win1_80_12Caps[1]! = 2114713280472525924854100063464 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (1:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 94 ≤ ((4447917535478938112802325260538:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : win1_80_12Caps[2]! = 4447917535478938112802325260538 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (2:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 95 ≤ ((9355393392254567035102297080153:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : win1_80_12Caps[3]! = 9355393392254567035102297080153 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (3:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 96 ≤ ((19677389075715576345651041252754:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_96_0Caps[0]! = 19677389075715576345651041252754 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 97 ≤ ((41387860896214316336672858575855:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_96_0Caps[1]! = 41387860896214316336672858575855 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 98 ≤ ((87051964431301327876944944724699:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_96_0Caps[2]! = 87051964431301327876944944724699 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 99 ≤ ((183098276585332080069130584791494:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_96_0Caps[3]! = 183098276585332080069130584791494 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 100 ≤ ((385114633049985844250673947519482:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_96_0Caps[4]! = 385114633049985844250673947519482 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 101 ≤ ((810020232130284164624621923861010:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_96_0Caps[5]! = 810020232130284164624621923861010 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 102 ≤ ((1703734007887830530631152729966790:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_96_0Caps[6]! = 1703734007887830530631152729966790 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 103 ≤ ((3583503198193499707072951948640868:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_96_0Caps[7]! = 3583503198193499707072951948640868 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (7:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 104 ≤ ((7537266600661327913793322554442262:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : win1_96_8Caps[0]! = 7537266600661327913793322554442262 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (0:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 105 ≤ ((15853312934158081130019655534981056:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : win1_96_8Caps[1]! = 15853312934158081130019655534981056 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (1:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 106 ≤ ((33344657510771957964324279420687891:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : win1_96_8Caps[2]! = 33344657510771957964324279420687891 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (2:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 107 ≤ ((70134638263445286996231247295565775:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : win1_96_8Caps[3]! = 70134638263445286996231247295565775 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (3:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 108 ≤ ((147515933444179106009258370032573587:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : win1_96_12Caps[0]! = 147515933444179106009258370032573587 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (0:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 109 ≤ ((310273990054445145490731445190532077:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : win1_96_12Caps[1]! = 310273990054445145490731445190532077 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (1:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 110 ≤ ((652607223661149990830456892696025056:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : win1_96_12Caps[2]! = 652607223661149990830456892696025056 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (2:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 111 ≤ ((1372645682092384336500927654042528546:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : win1_96_12Caps[3]! = 1372645682092384336500927654042528546 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (3:Fin 4)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 112 ≤ ((2887121654410969922628445912147501195:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_112_0Caps[0]! = 2887121654410969922628445912147501195 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 113 ≤ ((6072559554220917457398991606272800412:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_112_0Caps[1]! = 6072559554220917457398991606272800412 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 114 ≤ ((12772577386363014398668257135600330016:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_112_0Caps[2]! = 12772577386363014398668257135600330016 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 115 ≤ ((26864908314940128087223569362323782241:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_112_0Caps[3]! = 26864908314940128087223569362323782241 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 116 ≤ ((56505697684896082386718326975915665141:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_112_0Caps[4]! = 56505697684896082386718326975915665141 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 117 ≤ ((118849997780303326921291952797575769039:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_112_0Caps[5]! = 118849997780303326921291952797575769039 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 118 ≤ ((249980521976529724613948063857191034245:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_112_0Caps[6]! = 249980521976529724613948063857191034245 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 119 ≤ ((525791085003203484259580822440340160681:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_112_0Caps[7]! = 525791085003203484259580822440340160681 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (7:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 120 ≤ ((1105911361212967821631259753618585405516:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win1_112_8Caps[0]! = 1105911361212967821631259753618585405516 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_8 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 121 ≤ ((2326095139389439152264316294809178888144:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win1_112_8Caps[1]! = 2326095139389439152264316294809178888144 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_8 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 122 ≤ ((4892543316826192908948909691798096325215:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win1_112_10Caps[0]! = 4892543316826192908948909691798096325215 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_10 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 123 ≤ ((10290629338119483173714314618778536051171:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win1_112_10Caps[1]! = 10290629338119483173714314618778536051171 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_10 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 124 ≤ ((21644583877554229215883281669947854914166:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win1_112_12Caps[0]! = 21644583877554229215883281669947854914166 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_12 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 125 ≤ ((45525696035099977985341286292981443851516:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win1_112_12Caps[1]! = 45525696035099977985341286292981443851516 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_12 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 126 ≤ ((95755558820494313622437293644679411658781:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win1_112_14Caps[0]! = 95755558820494313622437293644679411658781 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_14 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (29/20:ℚ) 127 ≤ ((201405553741943387115462482739305782644822:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win1_112_14Caps[1]! = 201405553741943387115462482739305782644822 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_14 (1:Fin 2)

end GBLinnikHighQ3
