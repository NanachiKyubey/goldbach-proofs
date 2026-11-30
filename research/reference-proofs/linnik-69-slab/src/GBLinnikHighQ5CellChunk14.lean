import GBLinnikHighQ5MomentCaps
import GBLinnikHighQ5NamedScalarBridge
import GBLinnikHighQ5ScalarChunk14
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell132_0 (H : MomentCaps) {N : ℕ} (hL : slab N=132) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified132_0.layers[j.val]! direction)).toReal ≤
      (certified132_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice132_0[j.val]!
  have hs := scalar132_0 j
  have hUse : tilt.val≠2 ∨ 132≤94 :=
    (by decide +kernel : ∀ z : Fin 25, (choice132_0[z.val]!).val≠2 ∨ 132≤94) j
  exact probability_of_case (i:=96) (j:=j.val) hL (by decide) R E tilt certified132_0
    (H 132 (by decide) (by decide) tilt hUse) hs

theorem cell133_0 (H : MomentCaps) {N : ℕ} (hL : slab N=133) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified133_0.layers[j.val]! direction)).toReal ≤
      (certified133_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice133_0[j.val]!
  have hs := scalar133_0 j
  have hUse : tilt.val≠2 ∨ 133≤94 :=
    (by decide +kernel : ∀ z : Fin 25, (choice133_0[z.val]!).val≠2 ∨ 133≤94) j
  exact probability_of_case (i:=97) (j:=j.val) hL (by decide) R E tilt certified133_0
    (H 133 (by decide) (by decide) tilt hUse) hs

theorem cell134_0 (H : MomentCaps) {N : ℕ} (hL : slab N=134) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified134_0.layers[j.val]! direction)).toReal ≤
      (certified134_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice134_0[j.val]!
  have hs := scalar134_0 j
  have hUse : tilt.val≠2 ∨ 134≤94 :=
    (by decide +kernel : ∀ z : Fin 26, (choice134_0[z.val]!).val≠2 ∨ 134≤94) j
  exact probability_of_case (i:=98) (j:=j.val) hL (by decide) R E tilt certified134_0
    (H 134 (by decide) (by decide) tilt hUse) hs

theorem cell135_0 (H : MomentCaps) {N : ℕ} (hL : slab N=135) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified135_0.layers[j.val]! direction)).toReal ≤
      (certified135_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice135_0[j.val]!
  have hs := scalar135_0 j
  have hUse : tilt.val≠2 ∨ 135≤94 :=
    (by decide +kernel : ∀ z : Fin 26, (choice135_0[z.val]!).val≠2 ∨ 135≤94) j
  exact probability_of_case (i:=99) (j:=j.val) hL (by decide) R E tilt certified135_0
    (H 135 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ5
