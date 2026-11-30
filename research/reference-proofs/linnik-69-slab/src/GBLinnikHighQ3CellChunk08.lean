import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk08
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell108_0 (H : MomentCaps) {N : ℕ} (hL : slab N=108) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified108_0.layers[j.val]! direction)).toReal ≤
      (certified108_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice108_0[j.val]!
  have hs := scalar108_0 j
  have hUse : tilt.val=0 ∨ 108≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice108_0[z.val]!).val=0 ∨ 108≤131) j
  exact probability_of_case (i:=72) (j:=j.val) hL (by decide) R E tilt certified108_0
    (H 108 (by decide) (by decide) tilt hUse) hs

theorem cell109_0 (H : MomentCaps) {N : ℕ} (hL : slab N=109) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified109_0.layers[j.val]! direction)).toReal ≤
      (certified109_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice109_0[j.val]!
  have hs := scalar109_0 j
  have hUse : tilt.val=0 ∨ 109≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice109_0[z.val]!).val=0 ∨ 109≤131) j
  exact probability_of_case (i:=73) (j:=j.val) hL (by decide) R E tilt certified109_0
    (H 109 (by decide) (by decide) tilt hUse) hs

theorem cell110_0 (H : MomentCaps) {N : ℕ} (hL : slab N=110) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified110_0.layers[j.val]! direction)).toReal ≤
      (certified110_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice110_0[j.val]!
  have hs := scalar110_0 j
  have hUse : tilt.val=0 ∨ 110≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice110_0[z.val]!).val=0 ∨ 110≤131) j
  exact probability_of_case (i:=74) (j:=j.val) hL (by decide) R E tilt certified110_0
    (H 110 (by decide) (by decide) tilt hUse) hs

theorem cell111_0 (H : MomentCaps) {N : ℕ} (hL : slab N=111) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified111_0.layers[j.val]! direction)).toReal ≤
      (certified111_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice111_0[j.val]!
  have hs := scalar111_0 j
  have hUse : tilt.val=0 ∨ 111≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice111_0[z.val]!).val=0 ∨ 111≤131) j
  exact probability_of_case (i:=75) (j:=j.val) hL (by decide) R E tilt certified111_0
    (H 111 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
