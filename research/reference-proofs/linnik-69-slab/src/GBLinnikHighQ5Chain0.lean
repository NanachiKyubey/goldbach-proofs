import GBLinnikPairKernelLink
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ5W0Complete
import GBLinnikHighQ5ScalarData
import GBLinnikHighQ5Step0_0
import GBLinnikHighQ5Step0_32
import GBLinnikHighQ5Step0_64
import GBLinnikHighQ5Step0_96
import GBLinnikHighQ5Step0_128
import GBLinnikHighQ5Win0_64_18
import GBLinnikHighQ5Win0_64_24
import GBLinnikHighQ5Win0_96_0
import GBLinnikHighQ5Win0_96_8
import GBLinnikHighQ5Win0_96_16
import GBLinnikHighQ5Win0_96_24
import GBLinnikHighQ5Win0_128_0
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 900000
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikDir6
private theorem D0_0 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 0) v0_0 := by
  have hc := step0_0
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.start_eq, GBLinnikPairKernel.w2_eq] at hc
  exact dom_of_check hc
private theorem D0_32 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 32) v0_32 := by
  have hc := step0_32
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_0) (b:=v0_32) (start:=0) (len:=32) D0_0 hc
private theorem D0_64 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 64) v0_64 := by
  have hc := step0_64
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_32) (b:=v0_64) (start:=32) (len:=32) D0_32 hc
private theorem D0_96 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 96) v0_96 := by
  have hc := step0_96
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_64) (b:=v0_96) (start:=64) (len:=32) D0_64 hc
private theorem D0_128 : dominated (pairedBody (w3 W0) (pairedStart 11 W0 (w2 W0)) 128) v0_128 := by
  have hc := step0_128
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W0) (u:=pairedStart 11 W0 (w2 W0))
    (a:=v0_96) (b:=v0_128) (start:=96) (len:=32) D0_96 hc

theorem bound0_64_18 (j : Fin 6) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (82+j.val) ≤ (win0_64_18Caps[j.val]!:ℝ) := by
  have hc := win0_64_18
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=64) (offset:=18) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_64 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_64_24 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (88+j.val) ≤ (win0_64_24Caps[j.val]!:ℝ) := by
  have hc := win0_64_24
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=64) (offset:=24) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_64 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_96_0 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (96+j.val) ≤ (win0_96_0Caps[j.val]!:ℝ) := by
  have hc := win0_96_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=0) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_96_8 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (104+j.val) ≤ (win0_96_8Caps[j.val]!:ℝ) := by
  have hc := win0_96_8
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=8) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_96_16 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (112+j.val) ≤ (win0_96_16Caps[j.val]!:ℝ) := by
  have hc := win0_96_16
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=16) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_96_24 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (120+j.val) ≤ (win0_96_24Caps[j.val]!:ℝ) := by
  have hc := win0_96_24
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=96) (offset:=24) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_96 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound0_128_0 (j : Fin 8) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) (128+j.val) ≤ (win0_128_0Caps[j.val]!:ℝ) := by
  have hc := win0_128_0
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=128) (offset:=0) (w:=W0) (t:=(29/20:ℚ)) W0_len
    (by simpa only [show (29/20:ℚ)/3=(29/60:ℚ) by norm_num] using W0_cap)
    D0_128 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem moment0 (L : ℕ) (h0 : 86≤L) (h1 : L≤139) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (highTilt (0:Fin 3)) (L-4) ≤ (highCap L (0:Fin 3):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 82 ≤ ((42418073495732957395728494:ℕ):ℝ)
    have hv : (0:Fin 6).val=0 := rfl
    have hc : win0_64_18Caps[0]! = 42418073495732957395728494 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_18 (0:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 83 ≤ ((86357818107498823610198774:ℕ):ℝ)
    have hv : (1:Fin 6).val=1 := rfl
    have hc : win0_64_18Caps[1]! = 86357818107498823610198774 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_18 (1:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 84 ≤ ((175813614487458654019247397:ℕ):ℝ)
    have hv : (2:Fin 6).val=2 := rfl
    have hc : win0_64_18Caps[2]! = 175813614487458654019247397 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_18 (2:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 85 ≤ ((357934417902243148685712764:ℕ):ℝ)
    have hv : (3:Fin 6).val=3 := rfl
    have hc : win0_64_18Caps[3]! = 357934417902243148685712764 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_18 (3:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 86 ≤ ((728709669402676190085913302:ℕ):ℝ)
    have hv : (4:Fin 6).val=4 := rfl
    have hc : win0_64_18Caps[4]! = 728709669402676190085913302 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_18 (4:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 87 ≤ ((1483562042722580868228725718:ℕ):ℝ)
    have hv : (5:Fin 6).val=5 := rfl
    have hc : win0_64_18Caps[5]! = 1483562042722580868228725718 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_18 (5:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 88 ≤ ((3020348108882741725913554210:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_64_24Caps[0]! = 3020348108882741725913554210 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 89 ≤ ((6149055174024575435083336712:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_64_24Caps[1]! = 6149055174024575435083336712 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 90 ≤ ((12518718644710119122019470911:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_64_24Caps[2]! = 12518718644710119122019470911 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 91 ≤ ((25486574243201388742336735871:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_64_24Caps[3]! = 25486574243201388742336735871 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 92 ≤ ((51887547310405176164154576109:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_64_24Caps[4]! = 51887547310405176164154576109 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 93 ≤ ((105636720694911573585710453928:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_64_24Caps[5]! = 105636720694911573585710453928 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 94 ≤ ((215063528347099904178393305226:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_64_24Caps[6]! = 215063528347099904178393305226 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 95 ≤ ((437843298426910951589667742108:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_64_24Caps[7]! = 437843298426910951589667742108 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_64_24 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 96 ≤ ((891396139803255465236550475338:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_0Caps[0]! = 891396139803255465236550475338 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 97 ≤ ((1814775260851130035754265845572:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_0Caps[1]! = 1814775260851130035754265845572 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 98 ≤ ((3694664674447198327866669853003:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_0Caps[2]! = 3694664674447198327866669853003 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 99 ≤ ((7521895236179265701849662182827:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_0Caps[3]! = 7521895236179265701849662182827 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 100 ≤ ((15313681291884747039881332778783:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_0Caps[4]! = 15313681291884747039881332778783 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 101 ≤ ((31176833086341673102930851800439:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_0Caps[5]! = 31176833086341673102930851800439 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 102 ≤ ((63472332582208117269255212836824:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_0Caps[6]! = 63472332582208117269255212836824 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 103 ≤ ((129222156626789438257191828514088:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_0Caps[7]! = 129222156626789438257191828514088 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_0 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 104 ≤ ((263081054542780025653565433502752:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_8Caps[0]! = 263081054542780025653565433502752 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 105 ≤ ((535602042277619178615631656834619:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_8Caps[1]! = 535602042277619178615631656834619 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 106 ≤ ((1090422825250687886994158687712568:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_8Caps[2]! = 1090422825250687886994158687712568 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 107 ≤ ((2219973041091200021728193718467773:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_8Caps[3]! = 2219973041091200021728193718467773 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 108 ≤ ((4519605439423083968483171065444396:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_8Caps[4]! = 4519605439423083968483171065444396 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 109 ≤ ((9201389149462677116190604368010689:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_8Caps[5]! = 9201389149462677116190604368010689 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 110 ≤ ((18732956569718872352519549532024154:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_8Caps[6]! = 18732956569718872352519549532024154 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 111 ≤ ((38138122058184695770385313303668735:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_8Caps[7]! = 38138122058184695770385313303668735 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_8 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 112 ≤ ((77644792043368113731121404404290800:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_16Caps[0]! = 77644792043368113731121404404290800 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 113 ≤ ((158075806057452869621744308120696362:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_16Caps[1]! = 158075806057452869621744308120696362 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 114 ≤ ((321824071247786036569370947008003949:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_16Caps[2]! = 321824071247786036569370947008003949 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 115 ≤ ((655196680340909977972469946966593827:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_16Caps[3]! = 655196680340909977972469946966593827 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 116 ≤ ((1333904982757361647207969661447978213:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_16Caps[4]! = 1333904982757361647207969661447978213 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 117 ≤ ((2715677179175189411578495018484243370:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_16Caps[5]! = 2715677179175189411578495018484243370 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 118 ≤ ((5528807012158867032381601810353339787:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_16Caps[6]! = 5528807012158867032381601810353339787 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 119 ≤ ((11256017446990307252938635222737252247:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_16Caps[7]! = 11256017446990307252938635222737252247 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_16 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 120 ≤ ((22915963506899437702762193819399097371:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_96_24Caps[0]! = 22915963506899437702762193819399097371 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 121 ≤ ((46654283355743673317769149245272397772:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_96_24Caps[1]! = 46654283355743673317769149245272397772 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 122 ≤ ((94982797963295155221051817482429407773:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_96_24Caps[2]! = 94982797963295155221051817482429407773 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 123 ≤ ((193374154914252511799267523056593247647:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_96_24Caps[3]! = 193374154914252511799267523056593247647 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 124 ≤ ((393687777492232146069726890254255346446:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_96_24Caps[4]! = 393687777492232146069726890254255346446 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 125 ≤ ((801503580541749033929595425168768608651:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_96_24Caps[5]! = 801503580541749033929595425168768608651 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 126 ≤ ((1631770331966825732762662686428909814723:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_96_24Caps[6]! = 1631770331966825732762662686428909814723 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 127 ≤ ((3322099444718300260695565597891829026940:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_96_24Caps[7]! = 3322099444718300260695565597891829026940 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_96_24 (7:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 128 ≤ ((6763418719132139577294983861502768178153:ℕ):ℝ)
    have hv : (0:Fin 8).val=0 := rfl
    have hc : win0_128_0Caps[0]! = 6763418719132139577294983861502768178153 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (0:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 129 ≤ ((13769555730407240202164802397143509778161:ℕ):ℝ)
    have hv : (1:Fin 8).val=1 := rfl
    have hc : win0_128_0Caps[1]! = 13769555730407240202164802397143509778161 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (1:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 130 ≤ ((28033260207996575634362401602794240283820:ℕ):ℝ)
    have hv : (2:Fin 8).val=2 := rfl
    have hc : win0_128_0Caps[2]! = 28033260207996575634362401602794240283820 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (2:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 131 ≤ ((57072554906508691842170174114936922526259:ℕ):ℝ)
    have hv : (3:Fin 8).val=3 := rfl
    have hc : win0_128_0Caps[3]! = 57072554906508691842170174114936922526259 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (3:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 132 ≤ ((116193289341229819477898635738161200092192:ℕ):ℝ)
    have hv : (4:Fin 8).val=4 := rfl
    have hc : win0_128_0Caps[4]! = 116193289341229819477898635738161200092192 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (4:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 133 ≤ ((236556454786196761036060262111503467309124:ℕ):ℝ)
    have hv : (5:Fin 8).val=5 := rfl
    have hc : win0_128_0Caps[5]! = 236556454786196761036060262111503467309124 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (5:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 134 ≤ ((481602334293697941990635301503598386181651:ℕ):ℝ)
    have hv : (6:Fin 8).val=6 := rfl
    have hc : win0_128_0Caps[6]! = 481602334293697941990635301503598386181651 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (6:Fin 8)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (29/20:ℚ) 135 ≤ ((980488234593432916230637788491291353216975:ℕ):ℝ)
    have hv : (7:Fin 8).val=7 := rfl
    have hc : win0_128_0Caps[7]! = 980488234593432916230637788491291353216975 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound0_128_0 (7:Fin 8)

end GBLinnikHighQ5
