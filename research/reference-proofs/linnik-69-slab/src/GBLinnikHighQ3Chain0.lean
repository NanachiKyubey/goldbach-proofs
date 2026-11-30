import GBLinnikPairKernelLink
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ3W0Complete
import GBLinnikHighQ3ScalarData
import GBLinnikHighQ3Step0_0
import GBLinnikHighQ3Step0_16
import GBLinnikHighQ3Step0_32
import GBLinnikHighQ3Step0_48
import GBLinnikHighQ3Step0_64
import GBLinnikHighQ3Step0_80
import GBLinnikHighQ3Step0_96
import GBLinnikHighQ3Step0_112
import GBLinnikHighQ3Step0_128
import GBLinnikHighQ3Win0_80_2
import GBLinnikHighQ3Win0_80_8
import GBLinnikHighQ3Win0_96_0
import GBLinnikHighQ3Win0_96_8
import GBLinnikHighQ3Win0_112_0
import GBLinnikHighQ3Win0_112_8
import GBLinnikHighQ3Win0_112_10
import GBLinnikHighQ3Win0_112_12
import GBLinnikHighQ3Win0_112_14
import GBLinnikHighQ3Win0_128_0
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikDir6
private theorem D0_0 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 0) v0_0 := by
  have hc := step0_0
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.start_eq, GBLinnikPairKernel.w2_eq] at hc
  exact dom_of_check hc
private theorem D0_16 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 16) v0_16 := by
  have hc := step0_16
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_0) (b:=v0_16) (start:=0) (len:=16) D0_0 hc
private theorem D0_32 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 32) v0_32 := by
  have hc := step0_32
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_16) (b:=v0_32) (start:=16) (len:=16) D0_16 hc
private theorem D0_48 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 48) v0_48 := by
  have hc := step0_48
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_32) (b:=v0_48) (start:=32) (len:=16) D0_32 hc
private theorem D0_64 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 64) v0_64 := by
  have hc := step0_64
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_48) (b:=v0_64) (start:=48) (len:=16) D0_48 hc
private theorem D0_80 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 80) v0_80 := by
  have hc := step0_80
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_64) (b:=v0_80) (start:=64) (len:=16) D0_64 hc
private theorem D0_96 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 96) v0_96 := by
  have hc := step0_96
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_80) (b:=v0_96) (start:=80) (len:=16) D0_80 hc
private theorem D0_112 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 112) v0_112 := by
  have hc := step0_112
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_96) (b:=v0_112) (start:=96) (len:=16) D0_96 hc
private theorem D0_128 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 128) v0_128 := by
  have hc := step0_128
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_112) (b:=v0_128) (start:=112) (len:=16) D0_112 hc

theorem bound0_80_2 (j : Fin 6) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (82+j.val) ≤ (win0_80_2Caps[j.val]!:ℝ) := by
  have hc := win0_80_2
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=80) (offset:=2) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_80 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_80_8 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (88+j.val) ≤ (win0_80_8Caps[j.val]!:ℝ) := by
  have hc := win0_80_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=80) (offset:=8) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_80 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_96_0 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (96+j.val) ≤ (win0_96_0Caps[j.val]!:ℝ) := by
  have hc := win0_96_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=0) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_96_8 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (104+j.val) ≤ (win0_96_8Caps[j.val]!:ℝ) := by
  have hc := win0_96_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=8) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_112_0 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (112+j.val) ≤ (win0_112_0Caps[j.val]!:ℝ) := by
  have hc := win0_112_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=0) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_112_8 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (120+j.val) ≤ (win0_112_8Caps[j.val]!:ℝ) := by
  have hc := win0_112_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=8) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_112_10 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (122+j.val) ≤ (win0_112_10Caps[j.val]!:ℝ) := by
  have hc := win0_112_10
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=10) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_112_12 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (124+j.val) ≤ (win0_112_12Caps[j.val]!:ℝ) := by
  have hc := win0_112_12
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=12) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_112_14 (j : Fin 2) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (126+j.val) ≤ (win0_112_14Caps[j.val]!:ℝ) := by
  have hc := win0_112_14
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=112) (offset:=14) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_112 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_128_0 (j : Fin 8) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) (128+j.val) ≤ (win0_128_0Caps[j.val]!:ℝ) := by
  have hc := win0_128_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=128) (offset:=0) (w:=W0) (t:=(11/10:ℚ)) W0_len
    (by simpa only [show (11/10:ℚ)/3=(11/30:ℚ) by norm_num] using W0_cap)
    D0_128 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem moment0 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (highTilt (0:Fin 2)) (L-4) ≤ (highCap L (0:Fin 2):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 82 ≤ ((6757068885571595:ℕ):ℝ)
    have hv : (0:Fin 6).val=0 := rfl
    have hc : win0_80_2Caps[0]! = 6757068885571595 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_2 (0:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 83 ≤ ((10492565275741991:ℕ):ℝ)
    have hv : (1:Fin 6).val=1 := rfl
    have hc : win0_80_2Caps[1]! = 10492565275741991 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_2 (1:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 84 ≤ ((16293148682745161:ℕ):ℝ)
    have hv : (2:Fin 6).val=2 := rfl
    have hc : win0_80_2Caps[2]! = 16293148682745161 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_2 (2:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 85 ≤ ((25300457175274341:ℕ):ℝ)
    have hv : (3:Fin 6).val=3 := rfl
    have hc : win0_80_2Caps[3]! = 25300457175274341 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_2 (3:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 86 ≤ ((39287258453058854:ℕ):ℝ)
    have hv : (4:Fin 6).val=4 := rfl
    have hc : win0_80_2Caps[4]! = 39287258453058854 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_2 (4:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 87 ≤ ((61006356084816199:ℕ):ℝ)
    have hv : (5:Fin 6).val=5 := rfl
    have hc : win0_80_2Caps[5]! = 61006356084816199 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_2 (5:Fin 6)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 88 ≤ ((94732380955826969:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_80_8Caps[0]! = 94732380955826969 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 89 ≤ ((147103100315629091:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_80_8Caps[1]! = 147103100315629091 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 90 ≤ ((228425826215648112:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_80_8Caps[2]! = 228425826215648112 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 91 ≤ ((354706043421286443:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_80_8Caps[3]! = 354706043421286443 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 92 ≤ ((550797520136866078:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_80_8Caps[4]! = 550797520136866078 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 93 ≤ ((855293888948903735:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_80_8Caps[5]! = 855293888948903735 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 94 ≤ ((1328124431972059065:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_80_8Caps[6]! = 1328124431972059065 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 95 ≤ ((2062349030772913612:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_80_8Caps[7]! = 2062349030772913612 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_80_8 (7:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 96 ≤ ((3202473698552007854:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_0Caps[0]! = 3202473698552007854 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 97 ≤ ((4972891454672726698:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_0Caps[1]! = 4972891454672726698 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 98 ≤ ((7722046123156611575:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_0Caps[2]! = 7722046123156611575 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 99 ≤ ((11991011124933062866:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_0Caps[3]! = 11991011124933062866 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 100 ≤ ((18619980569488891986:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_0Caps[4]! = 18619980569488891986 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 101 ≤ ((28913631636398450226:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_0Caps[5]! = 28913631636398450226 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 102 ≤ ((44897903963683948239:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_0Caps[6]! = 44897903963683948239 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 103 ≤ ((69718733954142600890:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_0Caps[7]! = 69718733954142600890 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (7:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 104 ≤ ((108261220700321052371:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_8Caps[0]! = 108261220700321052371 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 105 ≤ ((168111084373283778511:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_8Caps[1]! = 168111084373283778511 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 106 ≤ ((261047646049910785689:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_8Caps[2]! = 261047646049910785689 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 107 ≤ ((405362169095337519228:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_8Caps[3]! = 405362169095337519228 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 108 ≤ ((629457845364814322618:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_8Caps[4]! = 629457845364814322618 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 109 ≤ ((977439955815893060932:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_8Caps[5]! = 977439955815893060932 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 110 ≤ ((1517796430372182777605:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_8Caps[6]! = 1517796430372182777605 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 111 ≤ ((2356877267374921784457:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_8Caps[7]! = 2356877267374921784457 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (7:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 112 ≤ ((3659825758731070731108:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_112_0Caps[0]! = 3659825758731070731108 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 113 ≤ ((5683081087629477780385:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_112_0Caps[1]! = 5683081087629477780385 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 114 ≤ ((8824849288410340000882:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_112_0Caps[2]! = 8824849288410340000882 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 115 ≤ ((13703475980005448028098:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_112_0Caps[3]! = 13703475980005448028098 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 116 ≤ ((21279145771497404848378:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_112_0Caps[4]! = 21279145771497404848378 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 117 ≤ ((33042860550603066484200:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_112_0Caps[5]! = 33042860550603066484200 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 118 ≤ ((51309890330724684547415:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_112_0Caps[6]! = 51309890330724684547415 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 119 ≤ ((79675452051030958775500:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_112_0Caps[7]! = 79675452051030958775500 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_0 (7:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 120 ≤ ((123722300544970837648528:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win0_112_8Caps[0]! = 123722300544970837648528 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_8 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 121 ≤ ((192119495871914988886834:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win0_112_8Caps[1]! = 192119495871914988886834 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_8 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 122 ≤ ((298328600405592574523742:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win0_112_10Caps[0]! = 298328600405592574523742 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_10 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 123 ≤ ((463253110086261461549539:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win0_112_10Caps[1]! = 463253110086261461549539 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_10 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 124 ≤ ((719352566450165237392789:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win0_112_12Caps[0]! = 719352566450165237392789 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_12 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 125 ≤ ((1117031066537501026456333:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win0_112_12Caps[1]! = 1117031066537501026456333 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_12 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 126 ≤ ((1734557522375845073686272:ℕ):ℝ)
    have hv : (0:Fin 2).val=0 := rfl
    have hc : win0_112_14Caps[0]! = 1734557522375845073686272 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_14 (0:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 127 ≤ ((2693470121442548096252809:ℕ):ℝ)
    have hv : (1:Fin 2).val=1 := rfl
    have hc : win0_112_14Caps[1]! = 2693470121442548096252809 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_112_14 (1:Fin 2)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 128 ≤ ((4182496810648577284021666:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_128_0Caps[0]! = 4182496810648577284021666 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (0:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 129 ≤ ((6494699699868838950564543:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_128_0Caps[1]! = 6494699699868838950564543 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (1:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 130 ≤ ((10085153951825157263520822:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_128_0Caps[2]! = 10085153951825157263520822 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (2:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 131 ≤ ((15660513193654657918702655:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_128_0Caps[3]! = 15660513193654657918702655 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (3:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 132 ≤ ((24318089233167663777419034:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_128_0Caps[4]! = 24318089233167663777419034 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (4:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 133 ≤ ((37761818989534209723955374:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_128_0Caps[5]! = 37761818989534209723955374 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (5:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 134 ≤ ((58637624073753816356083596:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_128_0Caps[6]! = 58637624073753816356083596 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (6:Fin 8)
  · change moment GBLinnikHighQ3Actual.p GBLinnikHighQ3Actual.q (11/10:ℚ) 135 ≤ ((91054166665060320553450385:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_128_0Caps[7]! = 91054166665060320553450385 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (7:Fin 8)

end GBLinnikHighQ3
