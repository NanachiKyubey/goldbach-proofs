import GBLinnikHighQ2WideC1_0
import GBLinnikHighQ2WideC1_32
import GBLinnikHighQ2WideC1_64
import GBLinnikHighQ2WideC1_96
import GBLinnikHighQ2WideC1_80
import GBLinnikHighQ2WideC1_88
import GBLinnikHighQ2WideC1_104
import GBLinnikHighQ2WideC1_112
import GBLinnikHighQ2W1FastComplete
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ2WideWin1_64_16
import GBLinnikHighQ2WideWin1_88_0
import GBLinnikHighQ2WideWin1_96_0
import GBLinnikHighQ2WideWin1_104_0
import GBLinnikHighQ2WideWin1_104_4
import GBLinnikHighQ2WideWin1_112_0
import GBLinnikHighQ2ScalarData
namespace GBLinnikHighQ2
open GBLinnikGateFree
set_option maxRecDepth 16000
set_option maxHeartbeats 250000
open GBLinnikDir6 in
private theorem wideDom1_0 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 0) wide1_0 :=
  dom_of_check (a:=pairedStart 11 W1 (w2 W1)) (b:=wide1_0) check1_0
open GBLinnikDir6 in
private theorem wideDom1_32 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 32) wide1_32 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_0) (b:=wide1_32) (start:=0) (len:=32) wideDom1_0 check1_32
open GBLinnikDir6 in
private theorem wideDom1_64 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 64) wide1_64 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_32) (b:=wide1_64) (start:=32) (len:=32) wideDom1_32 check1_64
open GBLinnikDir6 in
private theorem wideDom1_96 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 96) wide1_96 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_64) (b:=wide1_96) (start:=64) (len:=32) wideDom1_64 check1_96
open GBLinnikDir6 in
private theorem wideDom1_80 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 80) wide1_80 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_64) (b:=wide1_80) (start:=64) (len:=16) wideDom1_64 check1_80
open GBLinnikDir6 in
private theorem wideDom1_88 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 88) wide1_88 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_80) (b:=wide1_88) (start:=80) (len:=8) wideDom1_80 check1_88
open GBLinnikDir6 in
private theorem wideDom1_104 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 104) wide1_104 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_96) (b:=wide1_104) (start:=96) (len:=8) wideDom1_96 check1_104
open GBLinnikDir6 in
private theorem wideDom1_112 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 112) wide1_112 :=
  paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=wide1_104) (b:=wide1_112) (start:=104) (len:=8) wideDom1_104 check1_112
theorem bound1_64_16 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) (80+j.val) ≤ (Win1_64_16caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=64) (offset:=16) (w:=W1)
    (t:=(283/200:ℚ)) W1_len
    (by simpa only [show (283/200:ℚ)/3=(283/600:ℚ) by norm_num] using W1_cap)
    wideDom1_64 Win1_64_16 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_88_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) (88+j.val) ≤ (Win1_88_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=88) (offset:=0) (w:=W1)
    (t:=(283/200:ℚ)) W1_len
    (by simpa only [show (283/200:ℚ)/3=(283/600:ℚ) by norm_num] using W1_cap)
    wideDom1_88 Win1_88_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_96_0 (j : Fin 8) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) (96+j.val) ≤ (Win1_96_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=96) (offset:=0) (w:=W1)
    (t:=(283/200:ℚ)) W1_len
    (by simpa only [show (283/200:ℚ)/3=(283/600:ℚ) by norm_num] using W1_cap)
    wideDom1_96 Win1_96_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_104_0 (j : Fin 4) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) (104+j.val) ≤ (Win1_104_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=104) (offset:=0) (w:=W1)
    (t:=(283/200:ℚ)) W1_len
    (by simpa only [show (283/200:ℚ)/3=(283/600:ℚ) by norm_num] using W1_cap)
    wideDom1_104 Win1_104_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_104_4 (j : Fin 4) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) (108+j.val) ≤ (Win1_104_4caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=104) (offset:=4) (w:=W1)
    (t:=(283/200:ℚ)) W1_len
    (by simpa only [show (283/200:ℚ)/3=(283/600:ℚ) by norm_num] using W1_cap)
    wideDom1_104 Win1_104_4 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem bound1_112_0 (j : Fin 1) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) (112+j.val) ≤ (Win1_112_0caps[j.val]!:ℝ) := by
  have h := powered_moment_shift (B:=11) (start:=112) (offset:=0) (w:=W1)
    (t:=(283/200:ℚ)) W1_len
    (by simpa only [show (283/200:ℚ)/3=(283/600:ℚ) by norm_num] using W1_cap)
    wideDom1_112 Win1_112_0 (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h
theorem moments1 (L : ℕ) (h0 : 86≤L) (h1 : L≤116) :
    moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (highTilt (1:Fin 2)) (L-4) ≤ (highCap L (1:Fin 2):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 82 ≤ ((128771344907056738513468012:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win1_64_16caps[2]! = 128771344907056738513468012 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_16 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 83 ≤ ((266017295991712213221583517:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win1_64_16caps[3]! = 266017295991712213221583517 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_16 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 84 ≤ ((549541613536429577148073251:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win1_64_16caps[4]! = 549541613536429577148073251 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_16 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 85 ≤ ((1135249606333720284442485603:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win1_64_16caps[5]! = 1135249606333720284442485603 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_16 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 86 ≤ ((2345212496011895944926417194:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win1_64_16caps[6]! = 2345212496011895944926417194 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_16 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 87 ≤ ((4844769306476403001514827047:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win1_64_16caps[7]! = 4844769306476403001514827047 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_16 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 88 ≤ ((10008386470205179978129304600:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win1_88_0caps[0]! = 10008386470205179978129304600 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 89 ≤ ((20675455756976386357474256837:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win1_88_0caps[1]! = 20675455756976386357474256837 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 90 ≤ ((42711632917674944128644888536:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win1_88_0caps[2]! = 42711632917674944128644888536 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 91 ≤ ((88234274085635773396943322594:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win1_88_0caps[3]! = 88234274085635773396943322594 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 92 ≤ ((182275591223341317338184745261:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win1_88_0caps[4]! = 182275591223341317338184745261 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 93 ≤ ((376547501076194475766845727823:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win1_88_0caps[5]! = 376547501076194475766845727823 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 94 ≤ ((777877265034887491677140331924:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win1_88_0caps[6]! = 777877265034887491677140331924 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 95 ≤ ((1606950284458177097776345418900:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win1_88_0caps[7]! = 1606950284458177097776345418900 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_88_0 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 96 ≤ ((3319662292233550443808920149489:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : Win1_96_0caps[0]! = 3319662292233550443808920149489 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (0:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 97 ≤ ((6857808778173572435734446171124:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : Win1_96_0caps[1]! = 6857808778173572435734446171124 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (1:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 98 ≤ ((14166967169047674748788314486444:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : Win1_96_0caps[2]! = 14166967169047674748788314486444 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (2:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 99 ≤ ((29266342656681062647183152127555:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : Win1_96_0caps[3]! = 29266342656681062647183152127555 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (3:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 100 ≤ ((60458875748933309394395846907543:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : Win1_96_0caps[4]! = 60458875748933309394395846907543 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (4:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 101 ≤ ((124896919927513843947003154320439:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : Win1_96_0caps[5]! = 124896919927513843947003154320439 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (5:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 102 ≤ ((258014097694806484452809483876689:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : Win1_96_0caps[6]! = 258014097694806484452809483876689 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (6:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 103 ≤ ((533009794137531135108545573326797:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : Win1_96_0caps[7]! = 533009794137531135108545573326797 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (7:Fin 8)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 104 ≤ ((1101100569056708097757178995454103:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_104_0caps[0]! = 1101100569056708097757178995454103 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_0 (0:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 105 ≤ ((2274672245034443764585619439684437:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_104_0caps[1]! = 2274672245034443764585619439684437 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_0 (1:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 106 ≤ ((4699056995769803829289050828870821:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_104_0caps[2]! = 4699056995769803829289050828870821 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_0 (2:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 107 ≤ ((9707393594574087190479349169608700:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_104_0caps[3]! = 9707393594574087190479349169608700 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_0 (3:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 108 ≤ ((20053704264384731549218737837077166:ℕ):ℝ)
    have hv : (0:Fin 4).val=0 := rfl
    have hc : Win1_104_4caps[0]! = 20053704264384731549218737837077166 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_4 (0:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 109 ≤ ((41427298490171760435925259899791436:ℕ):ℝ)
    have hv : (1:Fin 4).val=1 := rfl
    have hc : Win1_104_4caps[1]! = 41427298490171760435925259899791436 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_4 (1:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 110 ≤ ((85581256882636626224991458376909968:ℕ):ℝ)
    have hv : (2:Fin 4).val=2 := rfl
    have hc : Win1_104_4caps[2]! = 85581256882636626224991458376909968 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_4 (2:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 111 ≤ ((176795312475742549392660788509836852:ℕ):ℝ)
    have hv : (3:Fin 4).val=3 := rfl
    have hc : Win1_104_4caps[3]! = 176795312475742549392660788509836852 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_104_4 (3:Fin 4)
  · change moment GBLinnikHighQ2Actual.p GBLinnikHighQ2Actual.q (283/200:ℚ) 112 ≤ ((365226994540406489841439705190913034:ℕ):ℝ)
    have hv : (0:Fin 1).val=0 := rfl
    have hc : Win1_112_0caps[0]! = 365226994540406489841439705190913034 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_112_0 (0:Fin 1)

#print axioms moments1
end GBLinnikHighQ2

