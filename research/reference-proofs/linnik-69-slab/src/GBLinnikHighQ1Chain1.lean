import GBLinnikHighQ1C1_0
import GBLinnikHighQ1C1_16
import GBLinnikHighQ1C1_32
import GBLinnikHighQ1C1_48
import GBLinnikHighQ1C1_64
import GBLinnikHighQ1C1_80
import GBLinnikHighQ1C1_88
import GBLinnikHighQ1C1_96
import GBLinnikHighQ1C1_104
import GBLinnikHighQ1W1Complete
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ1ScalarData
import GBLinnikHighQ1Win1_80_0
import GBLinnikHighQ1Win1_80_8
import GBLinnikHighQ1Win1_96_0
import GBLinnikHighQ1Win1_96_8
namespace GBLinnikHighQ1
open GBLinnikGateFree GBLinnikHighQ1Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 0
open GBLinnikDir6 in
private theorem d1_0 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 0) v1_0 :=
  dom_of_check (a:=pairedStart 11 W1 (w2 W1)) (b:=v1_0) check1_0
open GBLinnikDir6 in
private theorem d1_16 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 16) v1_16 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_0) (b:=v1_16) (start:=0) (len:=16) d1_0 check1_16
open GBLinnikDir6 in
private theorem d1_32 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 32) v1_32 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_16) (b:=v1_32) (start:=16) (len:=16) d1_16 check1_32
open GBLinnikDir6 in
private theorem d1_48 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 48) v1_48 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_32) (b:=v1_48) (start:=32) (len:=16) d1_32 check1_48
open GBLinnikDir6 in
private theorem d1_64 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 64) v1_64 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_48) (b:=v1_64) (start:=48) (len:=16) d1_48 check1_64
open GBLinnikDir6 in
private theorem d1_80 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 80) v1_80 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_64) (b:=v1_80) (start:=64) (len:=16) d1_64 check1_80
open GBLinnikDir6 in
private theorem d1_96 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 96) v1_96 := by
  simpa only [Nat.zero_add,Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_80) (b:=v1_96) (start:=80) (len:=16) d1_80 check1_96
theorem b1_80_0 (j : Fin 8) :
    moment p q (137/100:ℚ) (80+j.val) ≤ (win1_80_0caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=80) (offset:=0) (w:=W1)
    (t:=(137/100:ℚ)) lenW1
    (by simpa only [show (137/100:ℚ)/3=(137/300:ℚ) by norm_num] using capW1)
    d1_80 win1_80_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
open GBLinnikDir6 in
private theorem d1_88 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 88) v1_88 := by
  simpa only [Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_80) (b:=v1_88) (start:=80) (len:=8) d1_80 check1_88

theorem b1_80_8 (j : Fin 8) :
    moment p q (137/100:ℚ) (88+j.val) ≤ (win1_80_8caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=88) (offset:=0) (w:=W1)
    (t:=(137/100:ℚ)) lenW1
    (by simpa only [show (137/100:ℚ)/3=(137/300:ℚ) by norm_num] using capW1)
    d1_88 win1_80_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem b1_96_0 (j : Fin 8) :
    moment p q (137/100:ℚ) (96+j.val) ≤ (win1_96_0caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=96) (offset:=0) (w:=W1)
    (t:=(137/100:ℚ)) lenW1
    (by simpa only [show (137/100:ℚ)/3=(137/300:ℚ) by norm_num] using capW1)
    d1_96 win1_96_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
open GBLinnikDir6 in
private theorem d1_104 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 104) v1_104 := by
  simpa only [Nat.reduceAdd] using
    paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
      (a:=v1_96) (b:=v1_104) (start:=96) (len:=8) d1_96 check1_104

theorem b1_96_8 (j : Fin 3) :
    moment p q (137/100:ℚ) (104+j.val) ≤ (win1_96_8caps[j.val]!:ℝ) := by
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11) (start:=104) (offset:=0) (w:=W1)
    (t:=(137/100:ℚ)) lenW1
    (by simpa only [show (137/100:ℚ)/3=(137/300:ℚ) by norm_num] using capW1)
    d1_104 win1_96_8 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem moments1 (L : ℕ) (h0 : 86≤L) (h1 : L≤110) :
    moment p q (highTilt (1:Fin 2)) (L-4) ≤ (highCap L (1:Fin 2):ℝ) := by
  interval_cases L
  · change moment p q (137/100:ℚ) 82 ≤ ((6989709519815334854373704:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_80_0caps[2]! = 6989709519815334854373704 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_0 (2:Fin 8)
  · change moment p q (137/100:ℚ) 83 ≤ ((13944328264789234218878785:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_80_0caps[3]! = 13944328264789234218878785 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_0 (3:Fin 8)
  · change moment p q (137/100:ℚ) 84 ≤ ((27818653071568179754865402:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_80_0caps[4]! = 27818653071568179754865402 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_0 (4:Fin 8)
  · change moment p q (137/100:ℚ) 85 ≤ ((55497654417538728503286246:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_80_0caps[5]! = 55497654417538728503286246 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_0 (5:Fin 8)
  · change moment p q (137/100:ℚ) 86 ≤ ((110716713786462616419819615:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_80_0caps[6]! = 110716713786462616419819615 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_0 (6:Fin 8)
  · change moment p q (137/100:ℚ) 87 ≤ ((220877650342266446852696484:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_80_0caps[7]! = 220877650342266446852696484 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_0 (7:Fin 8)
  · change moment p q (137/100:ℚ) 88 ≤ ((440646564116503919778312982:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_80_8caps[0]! = 440646564116503919778312982 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (0:Fin 8)
  · change moment p q (137/100:ℚ) 89 ≤ ((879081275278412294301083374:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_80_8caps[1]! = 879081275278412294301083374 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (1:Fin 8)
  · change moment p q (137/100:ℚ) 90 ≤ ((1753750053948031233573830401:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_80_8caps[2]! = 1753750053948031233573830401 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (2:Fin 8)
  · change moment p q (137/100:ℚ) 91 ≤ ((3498697471446032363473059613:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_80_8caps[3]! = 3498697471446032363473059613 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (3:Fin 8)
  · change moment p q (137/100:ℚ) 92 ≤ ((6979834260436278992567528879:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_80_8caps[4]! = 6979834260436278992567528879 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (4:Fin 8)
  · change moment p q (137/100:ℚ) 93 ≤ ((13924636091802542080971604434:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_80_8caps[5]! = 13924636091802542080971604434 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (5:Fin 8)
  · change moment p q (137/100:ℚ) 94 ≤ ((27779384709295697618545003534:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_80_8caps[6]! = 27779384709295697618545003534 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (6:Fin 8)
  · change moment p q (137/100:ℚ) 95 ≤ ((55419348266352053679218950210:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_80_8caps[7]! = 55419348266352053679218950210 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_80_8 (7:Fin 8)
  · change moment p q (137/100:ℚ) 96 ≤ ((110560573594291758067979243308:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_96_0caps[0]! = 110560573594291758067979243308 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (0:Fin 8)
  · change moment p q (137/100:ℚ) 97 ≤ ((220566281151977103205963471366:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_96_0caps[1]! = 220566281151977103205963471366 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (1:Fin 8)
  · change moment p q (137/100:ℚ) 98 ≤ ((440025637717574507404508460520:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_96_0caps[2]! = 440025637717574507404508460520 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (2:Fin 8)
  · change moment p q (137/100:ℚ) 99 ≤ ((877843025640640028182942344240:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_96_0caps[3]! = 877843025640640028182942344240 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (3:Fin 8)
  · change moment p q (137/100:ℚ) 100 ≤ ((1751280719885794651771607098751:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_96_0caps[4]! = 1751280719885794651771607098751 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (4:Fin 8)
  · change moment p q (137/100:ℚ) 101 ≤ ((3493773052747375352242830669025:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_96_0caps[5]! = 3493773052747375352242830669025 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (5:Fin 8)
  · change moment p q (137/100:ℚ) 102 ≤ ((6970013762383648170467374234475:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_96_0caps[6]! = 6970013762383648170467374234475 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (6:Fin 8)
  · change moment p q (137/100:ℚ) 103 ≤ ((13905051460301491532566628879861:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_96_0caps[7]! = 13905051460301491532566628879861 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_0 (7:Fin 8)
  · change moment p q (137/100:ℚ) 104 ≤ ((27740327557005470034841922020790:ℕ):ℝ)
    have hv : (0:Fin 3).val=0 := rfl
    have hc : win1_96_8caps[0]! = 27740327557005470034841922020790 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_8 (0:Fin 3)
  · change moment p q (137/100:ℚ) 105 ≤ ((55341456965134410669096264830815:ℕ):ℝ)
    have hv : (1:Fin 3).val=1 := rfl
    have hc : win1_96_8caps[1]! = 55341456965134410669096264830815 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_8 (1:Fin 3)
  · change moment p q (137/100:ℚ) 106 ≤ ((110405220892349101792523604984767:ℕ):ℝ)
    have hv : (2:Fin 3).val=2 := rfl
    have hc : win1_96_8caps[2]! = 110405220892349101792523604984767 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using b1_96_8 (2:Fin 3)

end GBLinnikHighQ1
