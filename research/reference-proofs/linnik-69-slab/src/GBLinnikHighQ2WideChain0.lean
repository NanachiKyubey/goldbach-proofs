import GBLinnikHighQ2WideC0_0
import GBLinnikHighQ2WideC0_32
import GBLinnikHighQ2WideC0_64
import GBLinnikHighQ2WideC0_96
import GBLinnikHighQ2WideC0_128
import GBLinnikHighQ2WideC0_80
import GBLinnikHighQ2WideC0_88
import GBLinnikHighQ2WideC0_112
import GBLinnikHighQ2WideC0_120
import GBLinnikHighQ2W0FastComplete
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ2WideWin0_64_16
import GBLinnikHighQ2WideWin0_88_0
import GBLinnikHighQ2WideWin0_96_0
import GBLinnikHighQ2WideWin0_96_8
import GBLinnikHighQ2WideWin0_112_0
import GBLinnikHighQ2WideWin0_120_0
import GBLinnikHighQ2WideWin0_128_0
import GBLinnikHighQ2ScalarData
namespace GBLinnikHighQ2
open GBLinnikGateFree
set_option maxRecDepth 16000
set_option maxHeartbeats 250000
open GBLinnikDir6 in
private theorem wideDom0_0 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 0) wide0_0 :=
  dom_of_check (a:=pairedStart 11 W0 (w2 W0)) (b:=wide0_0) check0_0
open GBLinnikDir6 in
private theorem wideDom0_32 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 32) wide0_32 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_0) (b:=wide0_32) (start:=0) (len:=32) wideDom0_0 check0_32
open GBLinnikDir6 in
private theorem wideDom0_64 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 64) wide0_64 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_32) (b:=wide0_64) (start:=32) (len:=32) wideDom0_32 check0_64
open GBLinnikDir6 in
private theorem wideDom0_96 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 96) wide0_96 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_64) (b:=wide0_96) (start:=64) (len:=32) wideDom0_64 check0_96
open GBLinnikDir6 in
private theorem wideDom0_128 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 128) wide0_128 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_96) (b:=wide0_128) (start:=96) (len:=32) wideDom0_96 check0_128
open GBLinnikDir6 in
private theorem wideDom0_80 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 80) wide0_80 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_64) (b:=wide0_80) (start:=64) (len:=16) wideDom0_64 check0_80
open GBLinnikDir6 in
private theorem wideDom0_88 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 88) wide0_88 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_80) (b:=wide0_88) (start:=80) (len:=8) wideDom0_80 check0_88
open GBLinnikDir6 in
private theorem wideDom0_112 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 112) wide0_112 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_96) (b:=wide0_112) (start:=96) (len:=16) wideDom0_96 check0_112
open GBLinnikDir6 in
private theorem wideDom0_120 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 120) wide0_120 :=
  paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=wide0_112) (b:=wide0_120) (start:=112) (len:=8) wideDom0_112 check0_120
theorem bound0_64_16 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (80+j.val) ≤ (Win0_64_16caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=64) (offset:=16) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_64 Win0_64_16 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_88_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (88+j.val) ≤ (Win0_88_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=88) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_88 Win0_88_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_96_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (96+j.val) ≤ (Win0_96_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_96 Win0_96_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_96_8 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (104+j.val) ≤ (Win0_96_8caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_96 Win0_96_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_112_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (112+j.val) ≤ (Win0_112_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_112 Win0_112_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_120_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (120+j.val) ≤ (Win0_120_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=120) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_120 Win0_120_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound0_128_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) (128+j.val) ≤ (Win0_128_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=128) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    wideDom0_128 Win0_128_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem moments0 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (highTilt (0:Fin 2)) (L-4) ≤ (highCap L (0:Fin 2):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 82 ≤ ((12583058017573118:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_64_16caps[2]! = 12583058017573118 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_16 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 83 ≤ ((19690320067618314:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_64_16caps[3]! = 19690320067618314 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_16 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 84 ≤ ((30811962337513053:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_64_16caps[4]! = 30811962337513053 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_16 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 85 ≤ ((48215419163871873:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_64_16caps[5]! = 48215419163871873 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_16 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 86 ≤ ((75448835376060592:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_64_16caps[6]! = 75448835376060592 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_16 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 87 ≤ ((118064447541872909:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_64_16caps[7]! = 118064447541872909 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_16 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 88 ≤ ((184750551672590226:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win0_88_0caps[0]! = 184750551672590226 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 89 ≤ ((289102836128449546:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win0_88_0caps[1]! = 289102836128449546 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 90 ≤ ((452396217156088636:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_88_0caps[2]! = 452396217156088636 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 91 ≤ ((707922281146554334:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_88_0caps[3]! = 707922281146554334 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 92 ≤ ((1107776638356973299:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_88_0caps[4]! = 1107776638356973299 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 93 ≤ ((1733479964706062232:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_88_0caps[5]! = 1733479964706062232 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 94 ≤ ((2712598107081207337:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_88_0caps[6]! = 2712598107081207337 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 95 ≤ ((4244749692290046632:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_88_0caps[7]! = 4244749692290046632 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_88_0 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 96 ≤ ((6642304365921608269:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win0_96_0caps[0]! = 6642304365921608269 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 97 ≤ ((10394064545224937574:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win0_96_0caps[1]! = 10394064545224937574 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 98 ≤ ((16264924418360387320:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_96_0caps[2]! = 16264924418360387320 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 99 ≤ ((25451811157610901228:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_96_0caps[3]! = 25451811157610901228 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 100 ≤ ((39827710127619887345:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_96_0caps[4]! = 39827710127619887345 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 101 ≤ ((62323521613314187378:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_96_0caps[5]! = 62323521613314187378 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 102 ≤ ((97525600999678065936:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_96_0caps[6]! = 97525600999678065936 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 103 ≤ ((152610806503828509017:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_96_0caps[7]! = 152610806503828509017 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 104 ≤ ((238809688251776393875:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win0_96_8caps[0]! = 238809688251776393875 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 105 ≤ ((373696127840404371610:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win0_96_8caps[1]! = 373696127840404371610 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 106 ≤ ((584770230952190355114:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_96_8caps[2]! = 584770230952190355114 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 107 ≤ ((915064938864159066517:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_96_8caps[3]! = 915064938864159066517 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 108 ≤ ((1431919412432092648935:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_96_8caps[4]! = 1431919412432092648935 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 109 ≤ ((2240707871082699511957:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_96_8caps[5]! = 2240707871082699511957 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 110 ≤ ((3506322867773405999932:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_96_8caps[6]! = 3506322867773405999932 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 111 ≤ ((5486792924405109805011:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_96_8caps[7]! = 5486792924405109805011 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 112 ≤ ((8585888357303349061700:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win0_112_0caps[0]! = 8585888357303349061700 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 113 ≤ ((13435440358865315831065:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win0_112_0caps[1]! = 13435440358865315831065 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 114 ≤ ((21024156222367319657538:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_112_0caps[2]! = 21024156222367319657538 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 115 ≤ ((32899193045027014119704:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_112_0caps[3]! = 32899193045027014119704 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 116 ≤ ((51481585954336252808956:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_112_0caps[4]! = 51481585954336252808956 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 117 ≤ ((80559839110036168799723:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_112_0caps[5]! = 80559839110036168799723 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 118 ≤ ((126062310853016154253627:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_112_0caps[6]! = 126062310853016154253627 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 119 ≤ ((197265863815624191164531:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_112_0caps[7]! = 197265863815624191164531 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 120 ≤ ((308687195580828931607119:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win0_120_0caps[0]! = 308687195580828931607119 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 121 ≤ ((483042442337959894246250:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win0_120_0caps[1]! = 483042442337959894246250 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 122 ≤ ((755878458367332414034508:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_120_0caps[2]! = 755878458367332414034508 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 123 ≤ ((1182819965097457205480814:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_120_0caps[3]! = 1182819965097457205480814 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 124 ≤ ((1850910098816481235695479:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_120_0caps[4]! = 1850910098816481235695479 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 125 ≤ ((2896356419558723897388224:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_120_0caps[5]! = 2896356419558723897388224 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 126 ≤ ((4532300367548396171573304:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_120_0caps[6]! = 4532300367548396171573304 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 127 ≤ ((7092271693812257890791912:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_120_0caps[7]! = 7092271693812257890791912 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_120_0 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 128 ≤ ((11098188705072507943601274:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win0_128_0caps[0]! = 11098188705072507943601274 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 129 ≤ ((17366759347094451905413604:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win0_128_0caps[1]! = 17366759347094451905413604 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 130 ≤ ((27175995891633163736834886:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win0_128_0caps[2]! = 27175995891633163736834886 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 131 ≤ ((42525766541131250029342271:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win0_128_0caps[3]! = 42525766541131250029342271 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 132 ≤ ((66545521608299263394604500:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win0_128_0caps[4]! = 66545521608299263394604500 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 133 ≤ ((104132313434770422746405877:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win0_128_0caps[5]! = 104132313434770422746405877 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 134 ≤ ((162949188004766245652317151:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win0_128_0caps[6]! = 162949188004766245652317151 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (11/10:ℚ) 135 ≤ ((254987496379213070476961301:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win0_128_0caps[7]! = 254987496379213070476961301 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (7:Fin 8)

#print axioms moments0
end GBLinnikHighQ2

