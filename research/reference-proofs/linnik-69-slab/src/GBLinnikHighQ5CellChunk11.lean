import GBLinnikHighQ5MomentCaps
import GBLinnikHighQ5NamedScalarBridge
import GBLinnikHighQ5ScalarChunk11
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell120_0 (H : MomentCaps) {N : ℕ} (hL : slab N=120) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified120_0.layers[j.val]! direction)).toReal ≤
      (certified120_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice120_0[j.val]!
  have hs := scalar120_0 j
  have hUse : tilt.val≠2 ∨ 120≤94 :=
    (by decide +kernel : ∀ z : Fin 25, (choice120_0[z.val]!).val≠2 ∨ 120≤94) j
  exact probability_of_case (i:=84) (j:=j.val) hL (by decide) R E tilt certified120_0
    (H 120 (by decide) (by decide) tilt hUse) hs

theorem cell121_0 (H : MomentCaps) {N : ℕ} (hL : slab N=121) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified121_0.layers[j.val]! direction)).toReal ≤
      (certified121_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice121_0[j.val]!
  have hs := scalar121_0 j
  have hUse : tilt.val≠2 ∨ 121≤94 :=
    (by decide +kernel : ∀ z : Fin 25, (choice121_0[z.val]!).val≠2 ∨ 121≤94) j
  exact probability_of_case (i:=85) (j:=j.val) hL (by decide) R E tilt certified121_0
    (H 121 (by decide) (by decide) tilt hUse) hs

theorem cell122_0 (H : MomentCaps) {N : ℕ} (hL : slab N=122) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified122_0.layers[j.val]! direction)).toReal ≤
      (certified122_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice122_0[j.val]!
  have hs := scalar122_0 j
  have hUse : tilt.val≠2 ∨ 122≤94 :=
    (by decide +kernel : ∀ z : Fin 25, (choice122_0[z.val]!).val≠2 ∨ 122≤94) j
  exact probability_of_case (i:=86) (j:=j.val) hL (by decide) R E tilt certified122_0
    (H 122 (by decide) (by decide) tilt hUse) hs

theorem cell123_0 (H : MomentCaps) {N : ℕ} (hL : slab N=123) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified123_0.layers[j.val]! direction)).toReal ≤
      (certified123_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice123_0[j.val]!
  have hs := scalar123_0 j
  have hUse : tilt.val≠2 ∨ 123≤94 :=
    (by decide +kernel : ∀ z : Fin 25, (choice123_0[z.val]!).val≠2 ∨ 123≤94) j
  exact probability_of_case (i:=87) (j:=j.val) hL (by decide) R E tilt certified123_0
    (H 123 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ5
