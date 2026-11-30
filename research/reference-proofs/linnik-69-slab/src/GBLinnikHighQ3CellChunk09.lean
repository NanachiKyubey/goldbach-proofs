import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk09
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell112_0 (H : MomentCaps) {N : ℕ} (hL : slab N=112) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified112_0.layers[j.val]! direction)).toReal ≤
      (certified112_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice112_0[j.val]!
  have hs := scalar112_0 j
  have hUse : tilt.val=0 ∨ 112≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice112_0[z.val]!).val=0 ∨ 112≤131) j
  exact probability_of_case (i:=76) (j:=j.val) hL (by decide) R E tilt certified112_0
    (H 112 (by decide) (by decide) tilt hUse) hs

theorem cell113_0 (H : MomentCaps) {N : ℕ} (hL : slab N=113) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified113_0.layers[j.val]! direction)).toReal ≤
      (certified113_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice113_0[j.val]!
  have hs := scalar113_0 j
  have hUse : tilt.val=0 ∨ 113≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice113_0[z.val]!).val=0 ∨ 113≤131) j
  exact probability_of_case (i:=77) (j:=j.val) hL (by decide) R E tilt certified113_0
    (H 113 (by decide) (by decide) tilt hUse) hs

theorem cell114_0 (H : MomentCaps) {N : ℕ} (hL : slab N=114) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified114_0.layers[j.val]! direction)).toReal ≤
      (certified114_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice114_0[j.val]!
  have hs := scalar114_0 j
  have hUse : tilt.val=0 ∨ 114≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice114_0[z.val]!).val=0 ∨ 114≤131) j
  exact probability_of_case (i:=78) (j:=j.val) hL (by decide) R E tilt certified114_0
    (H 114 (by decide) (by decide) tilt hUse) hs

theorem cell115_0 (H : MomentCaps) {N : ℕ} (hL : slab N=115) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified115_0.layers[j.val]! direction)).toReal ≤
      (certified115_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice115_0[j.val]!
  have hs := scalar115_0 j
  have hUse : tilt.val=0 ∨ 115≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice115_0[z.val]!).val=0 ∨ 115≤131) j
  exact probability_of_case (i:=79) (j:=j.val) hL (by decide) R E tilt certified115_0
    (H 115 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
