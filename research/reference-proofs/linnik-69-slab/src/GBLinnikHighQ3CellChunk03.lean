import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk03
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell92_0 (H : MomentCaps) {N : ℕ} (hL : slab N=92) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified92_0.layers[j.val]! direction)).toReal ≤
      (certified92_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice92_0[j.val]!
  have hs := scalar92_0 j
  have hUse : tilt.val=0 ∨ 92≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice92_0[z.val]!).val=0 ∨ 92≤131) j
  exact probability_of_case (i:=52) (j:=j.val) hL (by decide) R E tilt certified92_0
    (H 92 (by decide) (by decide) tilt hUse) hs

theorem cell92_1 (H : MomentCaps) {N : ℕ} (hL : slab N=92) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified92_1.layers[j.val]! direction)).toReal ≤
      (certified92_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice92_1[j.val]!
  have hs := scalar92_1 j
  have hUse : tilt.val=0 ∨ 92≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice92_1[z.val]!).val=0 ∨ 92≤131) j
  exact probability_of_case (i:=53) (j:=j.val) hL (by decide) R E tilt certified92_1
    (H 92 (by decide) (by decide) tilt hUse) hs

theorem cell93_0 (H : MomentCaps) {N : ℕ} (hL : slab N=93) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified93_0.layers[j.val]! direction)).toReal ≤
      (certified93_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice93_0[j.val]!
  have hs := scalar93_0 j
  have hUse : tilt.val=0 ∨ 93≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice93_0[z.val]!).val=0 ∨ 93≤131) j
  exact probability_of_case (i:=54) (j:=j.val) hL (by decide) R E tilt certified93_0
    (H 93 (by decide) (by decide) tilt hUse) hs

theorem cell93_1 (H : MomentCaps) {N : ℕ} (hL : slab N=93) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified93_1.layers[j.val]! direction)).toReal ≤
      (certified93_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice93_1[j.val]!
  have hs := scalar93_1 j
  have hUse : tilt.val=0 ∨ 93≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice93_1[z.val]!).val=0 ∨ 93≤131) j
  exact probability_of_case (i:=55) (j:=j.val) hL (by decide) R E tilt certified93_1
    (H 93 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
