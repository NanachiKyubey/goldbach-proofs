import GBLinnikHighQ4WideC1_0
import GBLinnikHighQ4WideC1_16
import GBLinnikHighQ4WideC1_32
import GBLinnikHighQ4WideC1_48
import GBLinnikHighQ4WideC1_64
import GBLinnikHighQ4WideC1_80
import GBLinnikHighQ4WideC1_96
import GBLinnikHighQ4WideC1_112
import GBLinnikHighQ4WideC1_128
import GBLinnikHighQ4W1FastComplete
import GBLinnikHighQ4WindowShift
import GBLinnikHighQ4WideWin1_80_0
import GBLinnikHighQ4WideWin1_80_4
import GBLinnikHighQ4WideWin1_80_8
import GBLinnikHighQ4WideWin1_80_12
import GBLinnikHighQ4WideWin1_96_0
import GBLinnikHighQ4WideWin1_96_4
import GBLinnikHighQ4WideWin1_96_8
import GBLinnikHighQ4WideWin1_96_12
import GBLinnikHighQ4WideWin1_112_0
import GBLinnikHighQ4WideWin1_112_4
import GBLinnikHighQ4WideWin1_112_8
import GBLinnikHighQ4WideWin1_112_12
import GBLinnikHighQ4WideWin1_128_0
import GBLinnikHighQ4WideWin1_128_4
import GBLinnikHighQ4ScalarData
namespace GBLinnikHighQ4
open GBLinnikGateFree
set_option maxRecDepth 16000
set_option maxHeartbeats 250000
open GBLinnikDir6 in
private theorem wideDom1_0 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 0) wide1_0 :=
  dom_of_check (a:=pairedStart 11 W1 (w2 W1)) (b:=wide1_0) check1_0
open GBLinnikDir6 in
private theorem wideDom1_16 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 16) wide1_16 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_0) (b:=wide1_16) (start:=0) (len:=16) wideDom1_0 check1_16
open GBLinnikDir6 in
private theorem wideDom1_32 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 32) wide1_32 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_16) (b:=wide1_32) (start:=16) (len:=16) wideDom1_16 check1_32
open GBLinnikDir6 in
private theorem wideDom1_48 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 48) wide1_48 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_32) (b:=wide1_48) (start:=32) (len:=16) wideDom1_32 check1_48
open GBLinnikDir6 in
private theorem wideDom1_64 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 64) wide1_64 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_48) (b:=wide1_64) (start:=48) (len:=16) wideDom1_48 check1_64
open GBLinnikDir6 in
private theorem wideDom1_80 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 80) wide1_80 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_64) (b:=wide1_80) (start:=64) (len:=16) wideDom1_64 check1_80
open GBLinnikDir6 in
private theorem wideDom1_96 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 96) wide1_96 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_80) (b:=wide1_96) (start:=80) (len:=16) wideDom1_80 check1_96
open GBLinnikDir6 in
private theorem wideDom1_112 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 112) wide1_112 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_96) (b:=wide1_112) (start:=96) (len:=16) wideDom1_96 check1_112
open GBLinnikDir6 in
private theorem wideDom1_128 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 128) wide1_128 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_112) (b:=wide1_128) (start:=112) (len:=16) wideDom1_112 check1_128
theorem bound1_80_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (80+j.val) ≤ (Win1_80_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=0) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_80 Win1_80_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_80_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (84+j.val) ≤ (Win1_80_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=4) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_80 Win1_80_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_80_8 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (88+j.val) ≤ (Win1_80_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=8) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_80 Win1_80_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_80_12 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (92+j.val) ≤ (Win1_80_12caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=12) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_80 Win1_80_12 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_96_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (96+j.val) ≤ (Win1_96_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=0) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_96 Win1_96_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_96_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (100+j.val) ≤ (Win1_96_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=4) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_96 Win1_96_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_96_8 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (104+j.val) ≤ (Win1_96_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=8) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_96 Win1_96_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_96_12 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (108+j.val) ≤ (Win1_96_12caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=12) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_96 Win1_96_12 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_112_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (112+j.val) ≤ (Win1_112_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=0) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_112 Win1_112_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_112_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (116+j.val) ≤ (Win1_112_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=4) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_112 Win1_112_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_112_8 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (120+j.val) ≤ (Win1_112_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=8) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_112 Win1_112_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_112_12 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (124+j.val) ≤ (Win1_112_12caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=12) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_112 Win1_112_12 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_128_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (128+j.val) ≤ (Win1_128_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=128) (offset:=0) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_128 Win1_128_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_128_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) (132+j.val) ≤ (Win1_128_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=128) (offset:=4) (w:=W1)
    (t:=(29/20:ℚ)) W1_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W1_cap)
    wideDom1_128 Win1_128_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem moments1 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (highTilt (1:Fin 2)) (L-4) ≤ (highCap L (1:Fin 2):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 82 ≤ ((144878997446600297042201504:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_80_0caps[2]! = 144878997446600297042201504 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 83 ≤ ((299463171946446156762025377:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_80_0caps[3]! = 299463171946446156762025377 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 84 ≤ ((618987018301869452550000131:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_80_4caps[0]! = 618987018301869452550000131 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 85 ≤ ((1279439604581265719246302491:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_80_4caps[1]! = 1279439604581265719246302491 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 86 ≤ ((2644588860807677134411344836:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_80_4caps[2]! = 2644588860807677134411344836 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 87 ≤ ((5466340247240460330037703101:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_80_4caps[3]! = 5466340247240460330037703101 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_4 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 88 ≤ ((11298876849241614813835864473:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_80_8caps[0]! = 11298876849241614813835864473 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 89 ≤ ((23354684522670187176619066959:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_80_8caps[1]! = 23354684522670187176619066959 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 90 ≤ ((48273951246488458513016846417:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_80_8caps[2]! = 48273951246488458513016846417 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 91 ≤ ((99781906836279554605426406030:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_80_8caps[3]! = 99781906836279554605426406030 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_8 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 92 ≤ ((206248527673149660200914814510:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_80_12caps[0]! = 206248527673149660200914814510 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 93 ≤ ((426314415624126113538875552462:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_80_12caps[1]! = 426314415624126113538875552462 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 94 ≤ ((881189432772047763992379013441:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_80_12caps[2]! = 881189432772047763992379013441 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 95 ≤ ((1821413874802811942326827198569:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_80_12caps[3]! = 1821413874802811942326827198569 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_80_12 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 96 ≤ ((3764853666025634460701880158757:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_96_0caps[0]! = 3764853666025634460701880158757 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 97 ≤ ((7781935892838307823359348910714:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_96_0caps[1]! = 7781935892838307823359348910714 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 98 ≤ ((16085230451510742972404544146855:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_96_0caps[2]! = 16085230451510742972404544146855 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 99 ≤ ((33248113914823622010253945622322:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_96_0caps[3]! = 33248113914823622010253945622322 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 100 ≤ ((68723746293318601438452394441857:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_96_4caps[0]! = 68723746293318601438452394441857 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 101 ≤ ((142051793432890538067968747063406:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_96_4caps[1]! = 142051793432890538067968747063406 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 102 ≤ ((293620718744915449532798711081482:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_96_4caps[2]! = 293620718744915449532798711081482 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 103 ≤ ((606913436591219522465385053965531:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_96_4caps[3]! = 606913436591219522465385053965531 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_4 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 104 ≤ ((1254489077472503331699466055248784:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_96_8caps[0]! = 1254489077472503331699466055248784 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 105 ≤ ((2593027310266424733623674478630930:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_96_8caps[1]! = 2593027310266424733623674478630930 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 106 ≤ ((5359785013226253823183437530621144:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_96_8caps[2]! = 5359785013226253823183437530621144 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 107 ≤ ((11078672388616027608067287136371670:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_96_8caps[3]! = 11078672388616027608067287136371670 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 108 ≤ ((22899612771465603375148757978399703:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_96_12caps[0]! = 22899612771465603375148757978399703 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 109 ≤ ((47333500580712506546578984140381478:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_96_12caps[1]! = 47333500580712506546578984140381478 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 110 ≤ ((97838362411357272812850839924308553:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_96_12caps[2]! = 97838362411357272812850839924308553 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 111 ≤ ((202231959177332887679199603529417089:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_96_12caps[3]! = 202231959177332887679199603529417089 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_12 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 112 ≤ ((418013655989257707527217506105771088:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_112_0caps[0]! = 418013655989257707527217506105771088 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 113 ≤ ((864034743004196622237777886601916004:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_112_0caps[1]! = 864034743004196622237777886601916004 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 114 ≤ ((1785961120806296618902510541993420683:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_112_0caps[2]! = 1785961120806296618902510541993420683 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 115 ≤ ((3691584821764278562691380006818823808:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_112_0caps[3]! = 3691584821764278562691380006818823808 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 116 ≤ ((7630513382645483090404688195700349373:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_112_4caps[0]! = 7630513382645483090404688195700349373 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 117 ≤ ((15772288736648250618247254950549415483:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_112_4caps[1]! = 15772288736648250618247254950549415483 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 118 ≤ ((32601361080879080379520376679879837165:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_112_4caps[2]! = 32601361080879080379520376679879837165 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 119 ≤ ((67387104492138919889389110589241349768:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_112_4caps[3]! = 67387104492138919889389110589241349768 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_4 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 120 ≤ ((139289349290577749494095672616730652696:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_112_8caps[0]! = 139289349290577749494095672616730652696 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_8 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 121 ≤ ((287911539312697030342009086070842784924:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_112_8caps[1]! = 287911539312697030342009086070842784924 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_8 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 122 ≤ ((595114155286907995110248019091743894184:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_112_8caps[2]! = 595114155286907995110248019091743894184 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_8 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 123 ≤ ((1230103162871473185902867936636583364722:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_112_8caps[3]! = 1230103162871473185902867936636583364722 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_8 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 124 ≤ ((2542628053802098598187279486564183298818:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_112_12caps[0]! = 2542628053802098598187279486564183298818 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_12 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 125 ≤ ((5255622666589932535164524106428738947091:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_112_12caps[1]! = 5255622666589932535164524106428738947091 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_12 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 126 ≤ ((10863394767583399616207594342599477919376:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_112_12caps[2]! = 10863394767583399616207594342599477919376 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_12 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 127 ≤ ((22454686059927387527562136925083546648175:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_112_12caps[3]! = 22454686059927387527562136925083546648175 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_12 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 128 ≤ ((46413942152433651196763104457441621385754:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_128_0caps[0]! = 46413942152433651196763104457441621385754 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 129 ≤ ((95937845508805569142312666846740446263853:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_128_0caps[1]! = 95937845508805569142312666846740446263853 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 130 ≤ ((198304013316374780023315831612089703062716:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_128_0caps[2]! = 198304013316374780023315831612089703062716 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 131 ≤ ((409895436171644667462795203198605599529919:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_128_0caps[3]! = 409895436171644667462795203198605599529919 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 132 ≤ ((847256087464437542334444680653534861365098:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_128_4caps[0]! = 847256087464437542334444680653534861365098 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 133 ≤ ((1751283063952627097268367859438294054538914:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_128_4caps[1]! = 1751283063952627097268367859438294054538914 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 134 ≤ ((3619912155266470647968706662921604969336892:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_128_4caps[2]! = 3619912155266470647968706662921604969336892 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (29/20:ℚ) 135 ≤ ((7482379792036288605798770286513388951737034:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_128_4caps[3]! = 7482379792036288605798770286513388951737034 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_4 (3:Fin 4)

#print axioms moments1
end GBLinnikHighQ4

