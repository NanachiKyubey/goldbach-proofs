import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk06
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell100_0 (H : MomentCaps) {N : ℕ} (hL : slab N=100) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified100_0.layers[j.val]! direction)).toReal ≤
      (certified100_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice100_0[j.val]!
  have hs := scalar100_0 j
  have hUse : tilt.val=0 ∨ 100≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice100_0[z.val]!).val=0 ∨ 100≤131) j
  exact probability_of_case (i:=64) (j:=j.val) hL (by decide) R E tilt certified100_0
    (H 100 (by decide) (by decide) tilt hUse) hs

theorem cell101_0 (H : MomentCaps) {N : ℕ} (hL : slab N=101) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified101_0.layers[j.val]! direction)).toReal ≤
      (certified101_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice101_0[j.val]!
  have hs := scalar101_0 j
  have hUse : tilt.val=0 ∨ 101≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice101_0[z.val]!).val=0 ∨ 101≤131) j
  exact probability_of_case (i:=65) (j:=j.val) hL (by decide) R E tilt certified101_0
    (H 101 (by decide) (by decide) tilt hUse) hs

theorem cell102_0 (H : MomentCaps) {N : ℕ} (hL : slab N=102) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified102_0.layers[j.val]! direction)).toReal ≤
      (certified102_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice102_0[j.val]!
  have hs := scalar102_0 j
  have hUse : tilt.val=0 ∨ 102≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice102_0[z.val]!).val=0 ∨ 102≤131) j
  exact probability_of_case (i:=66) (j:=j.val) hL (by decide) R E tilt certified102_0
    (H 102 (by decide) (by decide) tilt hUse) hs

theorem cell103_0 (H : MomentCaps) {N : ℕ} (hL : slab N=103) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified103_0.layers[j.val]! direction)).toReal ≤
      (certified103_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice103_0[j.val]!
  have hs := scalar103_0 j
  have hUse : tilt.val=0 ∨ 103≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice103_0[z.val]!).val=0 ∨ 103≤131) j
  exact probability_of_case (i:=67) (j:=j.val) hL (by decide) R E tilt certified103_0
    (H 103 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
