import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk00
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell86_0 (H : MomentCaps) {N : ℕ} (hL : slab N=86) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified86_0.layers[j.val]! direction)).toReal ≤
      (certified86_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice86_0[j.val]!
  have hs := scalar86_0 j
  have hUse : tilt.val=0 ∨ 86≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice86_0[z.val]!).val=0 ∨ 86≤131) j
  exact probability_of_case (i:=40) (j:=j.val) hL (by decide) R E tilt certified86_0
    (H 86 (by decide) (by decide) tilt hUse) hs

theorem cell86_1 (H : MomentCaps) {N : ℕ} (hL : slab N=86) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified86_1.layers[j.val]! direction)).toReal ≤
      (certified86_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice86_1[j.val]!
  have hs := scalar86_1 j
  have hUse : tilt.val=0 ∨ 86≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice86_1[z.val]!).val=0 ∨ 86≤131) j
  exact probability_of_case (i:=41) (j:=j.val) hL (by decide) R E tilt certified86_1
    (H 86 (by decide) (by decide) tilt hUse) hs

theorem cell87_0 (H : MomentCaps) {N : ℕ} (hL : slab N=87) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified87_0.layers[j.val]! direction)).toReal ≤
      (certified87_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice87_0[j.val]!
  have hs := scalar87_0 j
  have hUse : tilt.val=0 ∨ 87≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice87_0[z.val]!).val=0 ∨ 87≤131) j
  exact probability_of_case (i:=42) (j:=j.val) hL (by decide) R E tilt certified87_0
    (H 87 (by decide) (by decide) tilt hUse) hs

theorem cell87_1 (H : MomentCaps) {N : ℕ} (hL : slab N=87) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified87_1.layers[j.val]! direction)).toReal ≤
      (certified87_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice87_1[j.val]!
  have hs := scalar87_1 j
  have hUse : tilt.val=0 ∨ 87≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice87_1[z.val]!).val=0 ∨ 87≤131) j
  exact probability_of_case (i:=43) (j:=j.val) hL (by decide) R E tilt certified87_1
    (H 87 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
