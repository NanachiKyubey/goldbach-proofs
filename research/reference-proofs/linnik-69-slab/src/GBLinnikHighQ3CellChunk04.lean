import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk04
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell94_0 (H : MomentCaps) {N : ℕ} (hL : slab N=94) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified94_0.layers[j.val]! direction)).toReal ≤
      (certified94_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice94_0[j.val]!
  have hs := scalar94_0 j
  have hUse : tilt.val=0 ∨ 94≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice94_0[z.val]!).val=0 ∨ 94≤131) j
  exact probability_of_case (i:=56) (j:=j.val) hL (by decide) R E tilt certified94_0
    (H 94 (by decide) (by decide) tilt hUse) hs

theorem cell94_1 (H : MomentCaps) {N : ℕ} (hL : slab N=94) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified94_1.layers[j.val]! direction)).toReal ≤
      (certified94_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice94_1[j.val]!
  have hs := scalar94_1 j
  have hUse : tilt.val=0 ∨ 94≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice94_1[z.val]!).val=0 ∨ 94≤131) j
  exact probability_of_case (i:=57) (j:=j.val) hL (by decide) R E tilt certified94_1
    (H 94 (by decide) (by decide) tilt hUse) hs

theorem cell95_0 (H : MomentCaps) {N : ℕ} (hL : slab N=95) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified95_0.layers[j.val]! direction)).toReal ≤
      (certified95_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice95_0[j.val]!
  have hs := scalar95_0 j
  have hUse : tilt.val=0 ∨ 95≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice95_0[z.val]!).val=0 ∨ 95≤131) j
  exact probability_of_case (i:=58) (j:=j.val) hL (by decide) R E tilt certified95_0
    (H 95 (by decide) (by decide) tilt hUse) hs

theorem cell95_1 (H : MomentCaps) {N : ℕ} (hL : slab N=95) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified95_1.layers[j.val]! direction)).toReal ≤
      (certified95_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice95_1[j.val]!
  have hs := scalar95_1 j
  have hUse : tilt.val=0 ∨ 95≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice95_1[z.val]!).val=0 ∨ 95≤131) j
  exact probability_of_case (i:=59) (j:=j.val) hL (by decide) R E tilt certified95_1
    (H 95 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
