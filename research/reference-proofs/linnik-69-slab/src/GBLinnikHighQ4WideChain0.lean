import GBLinnikHighQ4WideC0_0
import GBLinnikHighQ4WideC0_16
import GBLinnikHighQ4WideC0_32
import GBLinnikHighQ4WideC0_48
import GBLinnikHighQ4WideC0_64
import GBLinnikHighQ4WideC0_80
import GBLinnikHighQ4WideC0_96
import GBLinnikHighQ4WideC0_112
import GBLinnikHighQ4WideC0_128
import GBLinnikHighQ4W0FastComplete
import GBLinnikHighQ4WindowShift
import GBLinnikHighQ4WideWin0_80_0
import GBLinnikHighQ4WideWin0_80_4
import GBLinnikHighQ4WideWin0_80_8
import GBLinnikHighQ4WideWin0_80_12
import GBLinnikHighQ4WideWin0_96_0
import GBLinnikHighQ4WideWin0_96_4
import GBLinnikHighQ4WideWin0_96_8
import GBLinnikHighQ4WideWin0_96_12
import GBLinnikHighQ4WideWin0_112_0
import GBLinnikHighQ4WideWin0_112_4
import GBLinnikHighQ4WideWin0_112_8
import GBLinnikHighQ4WideWin0_112_12
import GBLinnikHighQ4WideWin0_128_0
import GBLinnikHighQ4WideWin0_128_4
import GBLinnikHighQ4ScalarData
namespace GBLinnikHighQ4
open GBLinnikGateFree
set_option maxRecDepth 16000
set_option maxHeartbeats 250000
open GBLinnikDir6 in
private theorem wideDom0_0 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 0) wide0_0 :=
  dom_of_check (a:=pairedStart 11 W0 (w2 W0)) (b:=wide0_0) check0_0
open GBLinnikDir6 in
private theorem wideDom0_16 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 16) wide0_16 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_0) (b:=wide0_16) (start:=0) (len:=16) wideDom0_0 check0_16
open GBLinnikDir6 in
private theorem wideDom0_32 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 32) wide0_32 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_16) (b:=wide0_32) (start:=16) (len:=16) wideDom0_16 check0_32
open GBLinnikDir6 in
private theorem wideDom0_48 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 48) wide0_48 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_32) (b:=wide0_48) (start:=32) (len:=16) wideDom0_32 check0_48
open GBLinnikDir6 in
private theorem wideDom0_64 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 64) wide0_64 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_48) (b:=wide0_64) (start:=48) (len:=16) wideDom0_48 check0_64
open GBLinnikDir6 in
private theorem wideDom0_80 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 80) wide0_80 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_64) (b:=wide0_80) (start:=64) (len:=16) wideDom0_64 check0_80
open GBLinnikDir6 in
private theorem wideDom0_96 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 96) wide0_96 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_80) (b:=wide0_96) (start:=80) (len:=16) wideDom0_80 check0_96
open GBLinnikDir6 in
private theorem wideDom0_112 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 112) wide0_112 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_96) (b:=wide0_112) (start:=96) (len:=16) wideDom0_96 check0_112
open GBLinnikDir6 in
private theorem wideDom0_128 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 128) wide0_128 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_112) (b:=wide0_128) (start:=112) (len:=16) wideDom0_112 check0_128
theorem bound0_80_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (80+j.val) ≤ (Win0_80_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_80 Win0_80_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_80_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (84+j.val) ≤ (Win0_80_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=4) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_80 Win0_80_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_80_8 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (88+j.val) ≤ (Win0_80_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_80 Win0_80_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_80_12 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (92+j.val) ≤ (Win0_80_12caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=80) (offset:=12) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_80 Win0_80_12 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_96_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (96+j.val) ≤ (Win0_96_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_96 Win0_96_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_96_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (100+j.val) ≤ (Win0_96_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=4) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_96 Win0_96_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_96_8 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (104+j.val) ≤ (Win0_96_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_96 Win0_96_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_96_12 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (108+j.val) ≤ (Win0_96_12caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=12) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_96 Win0_96_12 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_112_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (112+j.val) ≤ (Win0_112_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_112 Win0_112_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_112_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (116+j.val) ≤ (Win0_112_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=4) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_112 Win0_112_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_112_8 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (120+j.val) ≤ (Win0_112_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_112 Win0_112_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_112_12 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (124+j.val) ≤ (Win0_112_12caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=12) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_112 Win0_112_12 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_128_0 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (128+j.val) ≤ (Win0_128_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=128) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_128 Win0_128_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_128_4 (j : Fin 4) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) (132+j.val) ≤ (Win0_128_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=128) (offset:=4) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_128 Win0_128_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem moments0 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (highTilt (0:Fin 2)) (L-4) ≤ (highCap L (0:Fin 2):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 82 ≤ ((3228982503119693:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_80_0caps[2]! = 3228982503119693 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 83 ≤ ((4968464805274113:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_80_0caps[3]! = 4968464805274113 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 84 ≤ ((7645022194592516:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_80_4caps[0]! = 7645022194592516 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 85 ≤ ((11763465675863262:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_80_4caps[1]! = 11763465675863262 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 86 ≤ ((18100552627437831:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_80_4caps[2]! = 18100552627437831 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 87 ≤ ((27851486846541348:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_80_4caps[3]! = 27851486846541348 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_4 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 88 ≤ ((42855339538337591:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_80_8caps[0]! = 42855339538337591 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 89 ≤ ((65941906700705777:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_80_8caps[1]! = 65941906700705777 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 90 ≤ ((101465421829901908:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_80_8caps[2]! = 101465421829901908 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 91 ≤ ((156125784661934992:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_80_8caps[3]! = 156125784661934992 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 92 ≤ ((240232193537882274:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_80_12caps[0]! = 240232193537882274 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_12 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 93 ≤ ((369647508382002196:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_80_12caps[1]! = 369647508382002196 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_12 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 94 ≤ ((568780060273138952:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_80_12caps[2]! = 568780060273138952 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_12 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 95 ≤ ((875187176941085214:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_80_12caps[3]! = 875187176941085214 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_12 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 96 ≤ ((1346658683612472022:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_96_0caps[0]! = 1346658683612472022 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 97 ≤ ((2072116288003181959:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_96_0caps[1]! = 2072116288003181959 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 98 ≤ ((3188384695159657040:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_96_0caps[2]! = 3188384695159657040 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 99 ≤ ((4905997351392580062:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_96_0caps[3]! = 4905997351392580062 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 100 ≤ ((7548904049515959067:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_96_4caps[0]! = 7548904049515959067 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 101 ≤ ((11615569382399523032:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_96_4caps[1]! = 11615569382399523032 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 102 ≤ ((17872985509311461688:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_96_4caps[2]! = 17872985509311461688 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 103 ≤ ((27501330485876402185:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_96_4caps[3]! = 27501330485876402185 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_4 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 104 ≤ ((42316555400724276737:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_96_8caps[0]! = 42316555400724276737 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 105 ≤ ((65112881302593303115:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_96_8caps[1]! = 65112881302593303115 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 106 ≤ ((100189802454166770023:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_96_8caps[2]! = 100189802454166770023 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 107 ≤ ((154162991213316664500:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_96_8caps[3]! = 154162991213316664500 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 108 ≤ ((237212045030137304171:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_96_12caps[0]! = 237212045030137304171 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_12 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 109 ≤ ((365000406534732573422:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_96_12caps[1]! = 365000406534732573422 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_12 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 110 ≤ ((561629562711438593572:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_96_12caps[2]! = 561629562711438593572 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_12 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 111 ≤ ((864184699078443361228:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_96_12caps[3]! = 864184699078443361228 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_12 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 112 ≤ ((1329729152116397019169:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_112_0caps[0]! = 1329729152116397019169 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 113 ≤ ((2046066782350159718897:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_112_0caps[1]! = 2046066782350159718897 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 114 ≤ ((3148302253584880877590:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_112_0caps[2]! = 3148302253584880877590 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 115 ≤ ((4844322376937474811848:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_112_0caps[3]! = 4844322376937474811848 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 116 ≤ ((7454004553050640446702:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_112_4caps[0]! = 7454004553050640446702 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 117 ≤ ((11469547161411496299140:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_112_4caps[1]! = 11469547161411496299140 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 118 ≤ ((17648300500986266079876:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_112_4caps[2]! = 17648300500986266079876 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 119 ≤ ((27155606636644268524428:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_112_4caps[3]! = 27155606636644268524428 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_4 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 120 ≤ ((41784588422092483138699:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_112_8caps[0]! = 41784588422092483138699 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_8 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 121 ≤ ((64294340948834202518115:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_112_8caps[1]! = 64294340948834202518115 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_8 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 122 ≤ ((98930309928528317731760:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_112_8caps[2]! = 98930309928528317731760 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_8 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 123 ≤ ((152225002833986747920584:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_112_8caps[3]! = 152225002833986747920584 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_8 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 124 ≤ ((234230050709145196658154:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_112_12caps[0]! = 234230050709145196658154 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_12 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 125 ≤ ((360411993336247955837356:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_112_12caps[1]! = 360411993336247955837356 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_12 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 126 ≤ ((554569341815495158724705:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_112_12caps[2]! = 554569341815495158724705 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_12 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 127 ≤ ((853321090367098875575654:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_112_12caps[3]! = 853321090367098875575654 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_12 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 128 ≤ ((1313013244353273585917911:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_128_0caps[0]! = 1313013244353273585917911 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 129 ≤ ((2020345898248628873330135:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_128_0caps[1]! = 2020345898248628873330135 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 130 ≤ ((3108725345159683694298535:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_128_0caps[2]! = 3108725345159683694298535 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 131 ≤ ((4783425098654977951303392:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_128_0caps[3]! = 4783425098654977951303392 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (3:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 132 ≤ ((7360301457132723780679272:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win0_128_4caps[0]! = 7360301457132723780679272 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_4 (0:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 133 ≤ ((11325365496937452988234495:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win0_128_4caps[1]! = 11325365496937452988234495 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_4 (1:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 134 ≤ ((17426447062233544698105872:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win0_128_4caps[2]! = 17426447062233544698105872 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_4 (2:Fin 4)
  · change moment GBLinnikHighQ4Actual.p GBLinnikHighQ4Actual.q (11/10:ℚ) 135 ≤ ((26814239014185701975527127:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win0_128_4caps[3]! = 26814239014185701975527127 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_4 (3:Fin 4)

#print axioms moments0
end GBLinnikHighQ4

