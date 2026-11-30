import GBLinnikHighQ1PilotC0
import GBLinnikHighQ1PilotC16
import GBLinnikHighQ1PilotC32
import GBLinnikHighQ1PilotC48
import GBLinnikHighQ1PilotC64
import GBLinnikHighQ1PilotC80
import GBLinnikHighQ1PilotC96
import GBLinnikHighQ1C0_112
import GBLinnikHighQ1C0_128
import GBLinnikHighQ1W0Complete
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ1ScalarData
import GBLinnikHighQ1Win0_80_0
import GBLinnikHighQ1Win0_80_8
import GBLinnikHighQ1Win0_96_0
import GBLinnikHighQ1Win0_96_8
import GBLinnikHighQ1Win0_112_0
import GBLinnikHighQ1Win0_112_8
import GBLinnikHighQ1Win0_128_0
namespace GBLinnikHighQ1
open GBLinnikGateFree GBLinnikHighQ1Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 0
open GBLinnikDir6 in
private theorem d0_0 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 0) u0 :=
  dom_of_check (a:=pairedStart 11 W0 (w2 W0)) (b:=u0) check0
open GBLinnikDir6 in
private theorem d0_16 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 16) u16 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u0) (b:=u16) (start:=0) (len:=16) d0_0 check16
open GBLinnikDir6 in
private theorem d0_32 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 32) u32 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u16) (b:=u32) (start:=16) (len:=16) d0_16 check32
open GBLinnikDir6 in
private theorem d0_48 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 48) u48 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u32) (b:=u48) (start:=32) (len:=16) d0_32 check48
open GBLinnikDir6 in
private theorem d0_64 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 64) u64 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u48) (b:=u64) (start:=48) (len:=16) d0_48 check64
open GBLinnikDir6 in
private theorem d0_80 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 80) u80 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u64) (b:=u80) (start:=64) (len:=16) d0_64 check80
open GBLinnikDir6 in
private theorem d0_96 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 96) u96 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u80) (b:=u96) (start:=80) (len:=16) d0_80 check96
open GBLinnikDir6 in
private theorem d0_112 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 112) v0_112 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=u96) (b:=v0_112) (start:=96) (len:=16) d0_96 check0_112
open GBLinnikDir6 in
private theorem d0_128 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 128) v0_128 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
      (a:=v0_112) (b:=v0_128) (start:=112) (len:=16) d0_112 check0_128
theorem b0_80_0 (j : Fin 8) :
    moment p q (11/10:ℚ) (80+j.val) ≤ (win0_80_0caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=80) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_80 win0_80_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b0_80_8 (j : Fin 8) :
    moment p q (11/10:ℚ) (88+j.val) ≤ (win0_80_8caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=80) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_80 win0_80_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b0_96_0 (j : Fin 8) :
    moment p q (11/10:ℚ) (96+j.val) ≤ (win0_96_0caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=96) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_96 win0_96_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b0_96_8 (j : Fin 8) :
    moment p q (11/10:ℚ) (104+j.val) ≤ (win0_96_8caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=96) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_96 win0_96_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b0_112_0 (j : Fin 8) :
    moment p q (11/10:ℚ) (112+j.val) ≤ (win0_112_0caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=112) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_112 win0_112_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b0_112_8 (j : Fin 8) :
    moment p q (11/10:ℚ) (120+j.val) ≤ (win0_112_8caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=112) (offset:=8) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_112 win0_112_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b0_128_0 (j : Fin 8) :
    moment p q (11/10:ℚ) (128+j.val) ≤ (win0_128_0caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=128) (offset:=0) (w:=W0)
    (t:=(11/10:ℚ)) lenW0
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using capW0)
    d0_128 win0_128_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem moments0 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment p q (highTilt (0:Fin 2)) (L-4) ≤ (highCap L (0:Fin 2):ℝ) := by
  interval_cases L
  · change moment p q (11/10:ℚ) 82 ≤ ((17242521519889901:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_80_0caps[2]! = 17242521519889901 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_0 (2:Fin 8)
  · change moment p q (11/10:ℚ) 83 ≤ ((27087082018444941:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_80_0caps[3]! = 27087082018444941 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_0 (3:Fin 8)
  · change moment p q (11/10:ℚ) 84 ≤ ((42552362045593613:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_80_0caps[4]! = 42552362045593613 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_0 (4:Fin 8)
  · change moment p q (11/10:ℚ) 85 ≤ ((66847493151498618:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_80_0caps[5]! = 66847493151498618 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_0 (5:Fin 8)
  · change moment p q (11/10:ℚ) 86 ≤ ((105013850201695539:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_80_0caps[6]! = 105013850201695539 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_0 (6:Fin 8)
  · change moment p q (11/10:ℚ) 87 ≤ ((164971164833759897:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_80_0caps[7]! = 164971164833759897 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_0 (7:Fin 8)
  · change moment p q (11/10:ℚ) 88 ≤ ((259160914064681951:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_80_8caps[0]! = 259160914064681951 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (0:Fin 8)
  · change moment p q (11/10:ℚ) 89 ≤ ((407127996406307349:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_80_8caps[1]! = 407127996406307349 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (1:Fin 8)
  · change moment p q (11/10:ℚ) 90 ≤ ((639576407777853941:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_80_8caps[2]! = 639576407777853941 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (2:Fin 8)
  · change moment p q (11/10:ℚ) 91 ≤ ((1004740492751189678:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_80_8caps[3]! = 1004740492751189678 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (3:Fin 8)
  · change moment p q (11/10:ℚ) 92 ≤ ((1578393841573763529:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_80_8caps[4]! = 1578393841573763529 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (4:Fin 8)
  · change moment p q (11/10:ℚ) 93 ≤ ((2479572735388126754:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_80_8caps[5]! = 2479572735388126754 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (5:Fin 8)
  · change moment p q (11/10:ℚ) 94 ≤ ((3895276842997365503:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_80_8caps[6]! = 3895276842997365503 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (6:Fin 8)
  · change moment p q (11/10:ℚ) 95 ≤ ((6119272702795453972:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_80_8caps[7]! = 6119272702795453972 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_80_8 (7:Fin 8)
  · change moment p q (11/10:ℚ) 96 ≤ ((9613053387645670846:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_0caps[0]! = 9613053387645670846 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (0:Fin 8)
  · change moment p q (11/10:ℚ) 97 ≤ ((15101595622131802920:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_0caps[1]! = 15101595622131802920 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (1:Fin 8)
  · change moment p q (11/10:ℚ) 98 ≤ ((23723803663343817365:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_0caps[2]! = 23723803663343817365 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (2:Fin 8)
  · change moment p q (11/10:ℚ) 99 ≤ ((37268834130222935643:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_0caps[3]! = 37268834130222935643 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (3:Fin 8)
  · change moment p q (11/10:ℚ) 100 ≤ ((58547356996937629785:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_0caps[4]! = 58547356996937629785 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (4:Fin 8)
  · change moment p q (11/10:ℚ) 101 ≤ ((91974785449005368151:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_0caps[5]! = 91974785449005368151 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (5:Fin 8)
  · change moment p q (11/10:ℚ) 102 ≤ ((144487499006944391196:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_0caps[6]! = 144487499006944391196 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (6:Fin 8)
  · change moment p q (11/10:ℚ) 103 ≤ ((226982181388394474152:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_0caps[7]! = 226982181388394474152 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_0 (7:Fin 8)
  · change moment p q (11/10:ℚ) 104 ≤ ((356576943843501625006:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_8caps[0]! = 356576943843501625006 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (0:Fin 8)
  · change moment p q (11/10:ℚ) 105 ≤ ((560163429828241613661:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_8caps[1]! = 560163429828241613661 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (1:Fin 8)
  · change moment p q (11/10:ℚ) 106 ≤ ((879986982805877165292:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_8caps[2]! = 879986982805877165292 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (2:Fin 8)
  · change moment p q (11/10:ℚ) 107 ≤ ((1382412793532774171847:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_8caps[3]! = 1382412793532774171847 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (3:Fin 8)
  · change moment p q (11/10:ℚ) 108 ≤ ((2171697051945721563578:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_8caps[4]! = 2171697051945721563578 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (4:Fin 8)
  · change moment p q (11/10:ℚ) 109 ≤ ((3411620695533807359485:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_8caps[5]! = 3411620695533807359485 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (5:Fin 8)
  · change moment p q (11/10:ℚ) 110 ≤ ((5359474879332129339465:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_8caps[6]! = 5359474879332129339465 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (6:Fin 8)
  · change moment p q (11/10:ℚ) 111 ≤ ((8419450344805342709665:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_8caps[7]! = 8419450344805342709665 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_96_8 (7:Fin 8)
  · change moment p q (11/10:ℚ) 112 ≤ ((13226510983364902299391:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_112_0caps[0]! = 13226510983364902299391 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (0:Fin 8)
  · change moment p q (11/10:ℚ) 113 ≤ ((20778146244504803898406:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_112_0caps[1]! = 20778146244504803898406 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (1:Fin 8)
  · change moment p q (11/10:ℚ) 114 ≤ ((32641364211367669884311:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_112_0caps[2]! = 32641364211367669884311 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (2:Fin 8)
  · change moment p q (11/10:ℚ) 115 ≤ ((51277849665926206875511:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_112_0caps[3]! = 51277849665926206875511 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (3:Fin 8)
  · change moment p q (11/10:ℚ) 116 ≤ ((80554778703485978396812:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_112_0caps[4]! = 80554778703485978396812 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (4:Fin 8)
  · change moment p q (11/10:ℚ) 117 ≤ ((126547279656559415506344:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_112_0caps[5]! = 126547279656559415506344 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (5:Fin 8)
  · change moment p q (11/10:ℚ) 118 ≤ ((198799056609032089759768:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_112_0caps[6]! = 198799056609032089759768 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (6:Fin 8)
  · change moment p q (11/10:ℚ) 119 ≤ ((312302762019607086950602:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_112_0caps[7]! = 312302762019607086950602 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_0 (7:Fin 8)
  · change moment p q (11/10:ℚ) 120 ≤ ((490611056992459850754166:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_112_8caps[0]! = 490611056992459850754166 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (0:Fin 8)
  · change moment p q (11/10:ℚ) 121 ≤ ((770723921826577074276512:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_112_8caps[1]! = 770723921826577074276512 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (1:Fin 8)
  · change moment p q (11/10:ℚ) 122 ≤ ((1210766361474729222577398:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_112_8caps[2]! = 1210766361474729222577398 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (2:Fin 8)
  · change moment p q (11/10:ℚ) 123 ≤ ((1902049673302137636564767:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_112_8caps[3]! = 1902049673302137636564767 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (3:Fin 8)
  · change moment p q (11/10:ℚ) 124 ≤ ((2988019058559499904853486:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_112_8caps[4]! = 2988019058559499904853486 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (4:Fin 8)
  · change moment p q (11/10:ℚ) 125 ≤ ((4694019314343774664491549:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_112_8caps[5]! = 4694019314343774664491549 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (5:Fin 8)
  · change moment p q (11/10:ℚ) 126 ≤ ((7374055155852054173532110:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_112_8caps[6]! = 7374055155852054173532110 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (6:Fin 8)
  · change moment p q (11/10:ℚ) 127 ≤ ((11584249200876262924056041:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_112_8caps[7]! = 11584249200876262924056041 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_112_8 (7:Fin 8)
  · change moment p q (11/10:ℚ) 128 ≤ ((18198243261532302297304424:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_128_0caps[0]! = 18198243261532302297304424 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (0:Fin 8)
  · change moment p q (11/10:ℚ) 129 ≤ ((28588474178141794124602180:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_128_0caps[1]! = 28588474178141794124602180 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (1:Fin 8)
  · change moment p q (11/10:ℚ) 130 ≤ ((44910975442279563226934402:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_128_0caps[2]! = 44910975442279563226934402 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (2:Fin 8)
  · change moment p q (11/10:ℚ) 131 ≤ ((70552758566856982654357724:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_128_0caps[3]! = 70552758566856982654357724 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (3:Fin 8)
  · change moment p q (11/10:ℚ) 132 ≤ ((110834638877125340044186579:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_128_0caps[4]! = 110834638877125340044186579 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (4:Fin 8)
  · change moment p q (11/10:ℚ) 133 ≤ ((174115334859930659863196175:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_128_0caps[5]! = 174115334859930659863196175 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (5:Fin 8)
  · change moment p q (11/10:ℚ) 134 ≤ ((273525949646987142379909348:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_128_0caps[6]! = 273525949646987142379909348 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (6:Fin 8)
  · change moment p q (11/10:ℚ) 135 ≤ ((429694749378396116489439483:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_128_0caps[7]! = 429694749378396116489439483 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b0_128_0 (7:Fin 8)

end GBLinnikHighQ1
