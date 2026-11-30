import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk12
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell124_0 (H : MomentCaps) {N : ℕ} (hL : slab N=124) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified124_0.layers[j.val]! direction)).toReal ≤
      (certified124_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice124_0[j.val]!
  have hs := scalar124_0 j
  have hUse : tilt.val=0 ∨ 124≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice124_0[z.val]!).val=0 ∨ 124≤131) j
  exact probability_of_case (i:=88) (j:=j.val) hL (by decide) R E tilt certified124_0
    (H 124 (by decide) (by decide) tilt hUse) hs

theorem cell125_0 (H : MomentCaps) {N : ℕ} (hL : slab N=125) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified125_0.layers[j.val]! direction)).toReal ≤
      (certified125_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice125_0[j.val]!
  have hs := scalar125_0 j
  have hUse : tilt.val=0 ∨ 125≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice125_0[z.val]!).val=0 ∨ 125≤131) j
  exact probability_of_case (i:=89) (j:=j.val) hL (by decide) R E tilt certified125_0
    (H 125 (by decide) (by decide) tilt hUse) hs

theorem cell126_0 (H : MomentCaps) {N : ℕ} (hL : slab N=126) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified126_0.layers[j.val]! direction)).toReal ≤
      (certified126_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice126_0[j.val]!
  have hs := scalar126_0 j
  have hUse : tilt.val=0 ∨ 126≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice126_0[z.val]!).val=0 ∨ 126≤131) j
  exact probability_of_case (i:=90) (j:=j.val) hL (by decide) R E tilt certified126_0
    (H 126 (by decide) (by decide) tilt hUse) hs

theorem cell127_0 (H : MomentCaps) {N : ℕ} (hL : slab N=127) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified127_0.layers[j.val]! direction)).toReal ≤
      (certified127_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice127_0[j.val]!
  have hs := scalar127_0 j
  have hUse : tilt.val=0 ∨ 127≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice127_0[z.val]!).val=0 ∨ 127≤131) j
  exact probability_of_case (i:=91) (j:=j.val) hL (by decide) R E tilt certified127_0
    (H 127 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
