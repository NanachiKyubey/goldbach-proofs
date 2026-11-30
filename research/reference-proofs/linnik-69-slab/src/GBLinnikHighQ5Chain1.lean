import GBLinnikPairKernelLink
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ5W1Complete
import GBLinnikHighQ5ScalarData
import GBLinnikHighQ5Step1_0
import GBLinnikHighQ5Step1_32
import GBLinnikHighQ5Step1_64
import GBLinnikHighQ5Step1_96
import GBLinnikHighQ5Step1_128
import GBLinnikHighQ5Win1_64_18
import GBLinnikHighQ5Win1_64_24
import GBLinnikHighQ5Win1_96_0
import GBLinnikHighQ5Win1_96_8
import GBLinnikHighQ5Win1_96_16
import GBLinnikHighQ5Win1_96_24
import GBLinnikHighQ5Win1_128_0
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikDir6
private theorem D1_0 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 0) v1_0 := by
  have hc := step1_0
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.start_eq, GBLinnikPairKernel.w2_eq] at hc
  exact dom_of_check hc
private theorem D1_32 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 32) v1_32 := by
  have hc := step1_32
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_0) (b:=v1_32) (start:=0) (len:=32) D1_0 hc
private theorem D1_64 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 64) v1_64 := by
  have hc := step1_64
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_32) (b:=v1_64) (start:=32) (len:=32) D1_32 hc
private theorem D1_96 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 96) v1_96 := by
  have hc := step1_96
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_64) (b:=v1_96) (start:=64) (len:=32) D1_64 hc
private theorem D1_128 : dominated (pairedBody (w3 W1) (pairedStart 11 W1 (w2 W1)) 128) v1_128 := by
  have hc := step1_128
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W1) (u:=pairedStart 11 W1 (w2 W1))
    (a:=v1_96) (b:=v1_128) (start:=96) (len:=32) D1_96 hc

theorem bound1_64_18 (j : Fin 6) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (82+j.val) ≤ (win1_64_18Caps[j.val]!:ℝ) := by
  have hc := win1_64_18
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=64) (offset:=18) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_64 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_64_24 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (88+j.val) ≤ (win1_64_24Caps[j.val]!:ℝ) := by
  have hc := win1_64_24
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=64) (offset:=24) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_64 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_0 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (96+j.val) ≤ (win1_96_0Caps[j.val]!:ℝ) := by
  have hc := win1_96_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=0) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_8 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (104+j.val) ≤ (win1_96_8Caps[j.val]!:ℝ) := by
  have hc := win1_96_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=8) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_16 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (112+j.val) ≤ (win1_96_16Caps[j.val]!:ℝ) := by
  have hc := win1_96_16
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=16) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_96_24 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (120+j.val) ≤ (win1_96_24Caps[j.val]!:ℝ) := by
  have hc := win1_96_24
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=24) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound1_128_0 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) (128+j.val) ≤ (win1_128_0Caps[j.val]!:ℝ) := by
  have hc := win1_128_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=128) (offset:=0) (w:=W1) (t:=(11/10:ℚ)) W1_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W1_cap)
    D1_128 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem moment1 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (highTilt (1:Fin 3)) (L-4) ≤ (highCap L (1:Fin 3):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 82 ≤ ((1708635914856871:ℕ):ℝ)
    have hv : (0:Fin 6).val=0 := rfl
    have hc : win1_64_18Caps[0]! = 1708635914856871 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_18 (0:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 83 ≤ ((2608498011767852:ℕ):ℝ)
    have hv : (1:Fin 6).val=1 := rfl
    have hc : win1_64_18Caps[1]! = 2608498011767852 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_18 (1:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 84 ≤ ((3982277263630099:ℕ):ℝ)
    have hv : (2:Fin 6).val=2 := rfl
    have hc : win1_64_18Caps[2]! = 3982277263630099 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_18 (2:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 85 ≤ ((6079564677357297:ℕ):ℝ)
    have hv : (3:Fin 6).val=3 := rfl
    have hc : win1_64_18Caps[3]! = 6079564677357297 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_18 (3:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 86 ≤ ((9281399707804052:ℕ):ℝ)
    have hv : (4:Fin 6).val=4 := rfl
    have hc : win1_64_18Caps[4]! = 9281399707804052 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_18 (4:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 87 ≤ ((14169498294053890:ℕ):ℝ)
    have hv : (5:Fin 6).val=5 := rfl
    have hc : win1_64_18Caps[5]! = 14169498294053890 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_18 (5:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 88 ≤ ((21631940216925635:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_64_24Caps[0]! = 21631940216925635 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 89 ≤ ((33024517277756428:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_64_24Caps[1]! = 33024517277756428 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 90 ≤ ((50417056373321470:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_64_24Caps[2]! = 50417056373321470 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 91 ≤ ((76969469959360555:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_64_24Caps[3]! = 76969469959360555 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 92 ≤ ((117505855539873336:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_64_24Caps[4]! = 117505855539873336 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 93 ≤ ((179390947783068641:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_64_24Caps[5]! = 179390947783068641 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 94 ≤ ((273868158926759829:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_64_24Caps[6]! = 273868158926759829 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 95 ≤ ((418102305469156163:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_64_24Caps[7]! = 418102305469156163 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_64_24 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 96 ≤ ((638298170379471213:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_96_0Caps[0]! = 638298170379471213 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 97 ≤ ((974461361506161907:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_96_0Caps[1]! = 974461361506161907 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 98 ≤ ((1487666725114921316:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_96_0Caps[2]! = 1487666725114921316 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 99 ≤ ((2271154486514700061:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_96_0Caps[3]! = 2271154486514700061 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 100 ≤ ((3467270344983704248:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_96_0Caps[4]! = 3467270344983704248 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 101 ≤ ((5293327140302559058:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_96_0Caps[5]! = 5293327140302559058 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 102 ≤ ((8081086707630884223:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_96_0Caps[6]! = 8081086707630884223 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 103 ≤ ((12337035067593926694:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_96_0Caps[7]! = 12337035067593926694 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_0 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 104 ≤ ((18834401875638253875:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_96_8Caps[0]! = 18834401875638253875 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 105 ≤ ((28753642418932660126:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_96_8Caps[1]! = 28753642418932660126 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 106 ≤ ((43896905227414931647:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_96_8Caps[2]! = 43896905227414931647 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 107 ≤ ((67015450228742564681:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_96_8Caps[3]! = 67015450228742564681 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 108 ≤ ((102309503471140306665:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_96_8Caps[4]! = 102309503471140306665 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 109 ≤ ((156191363079408008184:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_96_8Caps[5]! = 156191363079408008184 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 110 ≤ ((238450399151675396859:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_96_8Caps[6]! = 238450399151675396859 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 111 ≤ ((364031607248136266155:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_96_8Caps[7]! = 364031607248136266155 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_8 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 112 ≤ ((555750846841322451130:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_96_16Caps[0]! = 555750846841322451130 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 113 ≤ ((848440075008953494228:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_96_16Caps[1]! = 848440075008953494228 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 114 ≤ ((1295275690221075637672:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_96_16Caps[2]! = 1295275690221075637672 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 115 ≤ ((1977439733149287356524:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_96_16Caps[3]! = 1977439733149287356524 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 116 ≤ ((3018869211965429562274:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_96_16Caps[4]! = 3018869211965429562274 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 117 ≤ ((4608773240858176418745:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_96_16Caps[5]! = 4608773240858176418745 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 118 ≤ ((7036008953297198979761:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_96_16Caps[6]! = 7036008953297198979761 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 119 ≤ ((10741561678957114166727:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_96_16Caps[7]! = 10741561678957114166727 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_16 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 120 ≤ ((16398664094290324308314:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_96_24Caps[0]! = 16398664094290324308314 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 121 ≤ ((25035110564184178725089:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_96_24Caps[1]! = 25035110564184178725089 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 122 ≤ ((38219989004098290271958:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_96_24Caps[2]! = 38219989004098290271958 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 123 ≤ ((58348756104066464909557:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_96_24Caps[3]! = 58348756104066464909557 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 124 ≤ ((89078448986898181260677:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_96_24Caps[4]! = 89078448986898181260677 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 125 ≤ ((135992103479324413034374:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_96_24Caps[5]! = 135992103479324413034374 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 126 ≤ ((207613091919377280962893:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_96_24Caps[6]! = 207613091919377280962893 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 127 ≤ ((316953667548325510787757:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_96_24Caps[7]! = 316953667548325510787757 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_96_24 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 128 ≤ ((483879071274283816003795:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win1_128_0Caps[0]! = 483879071274283816003795 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 129 ≤ ((738716643512445217920921:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win1_128_0Caps[1]! = 738716643512445217920921 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 130 ≤ ((1127765824129842371076236:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win1_128_0Caps[2]! = 1127765824129842371076236 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 131 ≤ ((1721709894663059887680914:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win1_128_0Caps[3]! = 1721709894663059887680914 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 132 ≤ ((2628457875605976210567400:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win1_128_0Caps[4]! = 2628457875605976210567400 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 133 ≤ ((4012749666587877226206256:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win1_128_0Caps[5]! = 4012749666587877226206256 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 134 ≤ ((6126086341475583793708570:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win1_128_0Caps[6]! = 6126086341475583793708570 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (11/10:ℚ) 135 ≤ ((9352423398039409716720400:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win1_128_0Caps[7]! = 9352423398039409716720400 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound1_128_0 (7:Fin 8)

end GBLinnikHighQ5
