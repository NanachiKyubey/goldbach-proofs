import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk02
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell90_0 (H : MomentCaps) {N : ℕ} (hL : slab N=90) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified90_0.layers[j.val]! direction)).toReal ≤
      (certified90_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice90_0[j.val]!
  have hs := scalar90_0 j
  have hUse : tilt.val=0 ∨ 90≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice90_0[z.val]!).val=0 ∨ 90≤131) j
  exact probability_of_case (i:=48) (j:=j.val) hL (by decide) R E tilt certified90_0
    (H 90 (by decide) (by decide) tilt hUse) hs

theorem cell90_1 (H : MomentCaps) {N : ℕ} (hL : slab N=90) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified90_1.layers[j.val]! direction)).toReal ≤
      (certified90_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice90_1[j.val]!
  have hs := scalar90_1 j
  have hUse : tilt.val=0 ∨ 90≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice90_1[z.val]!).val=0 ∨ 90≤131) j
  exact probability_of_case (i:=49) (j:=j.val) hL (by decide) R E tilt certified90_1
    (H 90 (by decide) (by decide) tilt hUse) hs

theorem cell91_0 (H : MomentCaps) {N : ℕ} (hL : slab N=91) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified91_0.layers[j.val]! direction)).toReal ≤
      (certified91_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice91_0[j.val]!
  have hs := scalar91_0 j
  have hUse : tilt.val=0 ∨ 91≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice91_0[z.val]!).val=0 ∨ 91≤131) j
  exact probability_of_case (i:=50) (j:=j.val) hL (by decide) R E tilt certified91_0
    (H 91 (by decide) (by decide) tilt hUse) hs

theorem cell91_1 (H : MomentCaps) {N : ℕ} (hL : slab N=91) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified91_1.layers[j.val]! direction)).toReal ≤
      (certified91_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice91_1[j.val]!
  have hs := scalar91_1 j
  have hUse : tilt.val=0 ∨ 91≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice91_1[z.val]!).val=0 ∨ 91≤131) j
  exact probability_of_case (i:=51) (j:=j.val) hL (by decide) R E tilt certified91_1
    (H 91 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
