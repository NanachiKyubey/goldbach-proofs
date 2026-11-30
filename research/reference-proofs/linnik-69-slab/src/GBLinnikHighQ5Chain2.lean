import GBLinnikPairKernelLink
import GBLinnikHighQ2WindowShift
import GBLinnikHighQ5W2Complete
import GBLinnikHighQ5ScalarData
import GBLinnikHighQ5Step2_0
import GBLinnikHighQ5Step2_32
import GBLinnikHighQ5Step2_64
import GBLinnikHighQ5Win2_64_18
import GBLinnikHighQ5Win2_64_24
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikDir6
private theorem D2_0 : dominated (pairedBody (w3 W2) (pairedStart 11 W2 (w2 W2)) 0) v2_0 := by
  have hc := step2_0
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.start_eq, GBLinnikPairKernel.w2_eq] at hc
  exact dom_of_check hc
private theorem D2_32 : dominated (pairedBody (w3 W2) (pairedStart 11 W2 (w2 W2)) 32) v2_32 := by
  have hc := step2_32
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W2) (u:=pairedStart 11 W2 (w2 W2))
    (a:=v2_0) (b:=v2_32) (start:=0) (len:=32) D2_0 hc
private theorem D2_64 : dominated (pairedBody (w3 W2) (pairedStart 11 W2 (w2 W2)) 64) v2_64 := by
  have hc := step2_64
  rw [GBLinnikPairKernel.vec_eq, GBLinnikPairKernel.body_eq, GBLinnikPairKernel.w3_eq] at hc
  exact paired_checkpoint_push (w:=w3 W2) (u:=pairedStart 11 W2 (w2 W2))
    (a:=v2_32) (b:=v2_64) (start:=32) (len:=32) D2_32 hc

theorem bound2_64_18 (j : Fin 6) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) (82+j.val) ≤ (win2_64_18Caps[j.val]!:ℝ) := by
  have hc := win2_64_18
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=64) (offset:=18) (w:=W2) (t:=(33/20:ℚ)) W2_len
    (by simpa only [show (33/20:ℚ)/3=(11/20:ℚ) by norm_num] using W2_cap)
    D2_64 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem bound2_64_24 (j : Fin 3) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) (88+j.val) ≤ (win2_64_24Caps[j.val]!:ℝ) := by
  have hc := win2_64_24
  rw [GBLinnikPairKernel.check_eq, GBLinnikPairKernel.body_eq,
    GBLinnikPairKernel.w2_eq, GBLinnikPairKernel.w3_eq] at hc
  have h := GBLinnikHighQ2.powered_moment_shift (B:=11)
    (start:=64) (offset:=24) (w:=W2) (t:=(33/20:ℚ)) W2_len
    (by simpa only [show (33/20:ℚ)/3=(11/20:ℚ) by norm_num] using W2_cap)
    D2_64 hc (j:=j.val) (by exact j.isLt)
  rw [getElem!_pos _ _ (by exact j.isLt)]
  exact h

theorem moment2 (L : ℕ) (h0 : 86≤L) (h1 : L≤94) :
    moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (highTilt (2:Fin 3)) (L-4) ≤ (highCap L (2:Fin 3):ℝ) := by
  interval_cases L
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 82 ≤ ((107326523848934683398159579289248:ℕ):ℝ)
    have hv : (0:Fin 6).val=0 := rfl
    have hc : win2_64_18Caps[0]! = 107326523848934683398159579289248 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_18 (0:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 83 ≤ ((260794650730353833603946510835230:ℕ):ℝ)
    have hv : (1:Fin 6).val=1 := rfl
    have hc : win2_64_18Caps[1]! = 260794650730353833603946510835230 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_18 (1:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 84 ≤ ((633709978139056384658224157799335:ℕ):ℝ)
    have hv : (2:Fin 6).val=2 := rfl
    have hc : win2_64_18Caps[2]! = 633709978139056384658224157799335 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_18 (2:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 85 ≤ ((1539865032893643299866133996226482:ℕ):ℝ)
    have hv : (3:Fin 6).val=3 := rfl
    have hc : win2_64_18Caps[3]! = 1539865032893643299866133996226482 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_18 (3:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 86 ≤ ((3741752087119441902515148391034092:ℕ):ℝ)
    have hv : (4:Fin 6).val=4 := rfl
    have hc : win2_64_18Caps[4]! = 3741752087119441902515148391034092 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_18 (4:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 87 ≤ ((9092171057305477554930731967872132:ℕ):ℝ)
    have hv : (5:Fin 6).val=5 := rfl
    have hc : win2_64_18Caps[5]! = 9092171057305477554930731967872132 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_18 (5:Fin 6)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 88 ≤ ((22093291219357774795789908132295996:ℕ):ℝ)
    have hv : (0:Fin 3).val=0 := rfl
    have hc : win2_64_24Caps[0]! = 22093291219357774795789908132295996 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_24 (0:Fin 3)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 89 ≤ ((53685062503269663599533147987185285:ℕ):ℝ)
    have hv : (1:Fin 3).val=1 := rfl
    have hc : win2_64_24Caps[1]! = 53685062503269663599533147987185285 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_24 (1:Fin 3)
  · change moment GBLinnikHighQ5Actual.p GBLinnikHighQ5Actual.q (33/20:ℚ) 90 ≤ ((130450795252154394531026483122636095:ℕ):ℝ)
    have hv : (2:Fin 3).val=2 := rfl
    have hc : win2_64_24Caps[2]! = 130450795252154394531026483122636095 := rfl
    simpa only [hv,hc,Nat.reduceAdd] using bound2_64_24 (2:Fin 3)

end GBLinnikHighQ5
