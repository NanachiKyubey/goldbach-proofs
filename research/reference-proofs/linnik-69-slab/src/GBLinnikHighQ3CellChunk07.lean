import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk07
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell104_0 (H : MomentCaps) {N : ℕ} (hL : slab N=104) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified104_0.layers[j.val]! direction)).toReal ≤
      (certified104_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice104_0[j.val]!
  have hs := scalar104_0 j
  have hUse : tilt.val=0 ∨ 104≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice104_0[z.val]!).val=0 ∨ 104≤131) j
  exact probability_of_case (i:=68) (j:=j.val) hL (by decide) R E tilt certified104_0
    (H 104 (by decide) (by decide) tilt hUse) hs

theorem cell105_0 (H : MomentCaps) {N : ℕ} (hL : slab N=105) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified105_0.layers[j.val]! direction)).toReal ≤
      (certified105_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice105_0[j.val]!
  have hs := scalar105_0 j
  have hUse : tilt.val=0 ∨ 105≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice105_0[z.val]!).val=0 ∨ 105≤131) j
  exact probability_of_case (i:=69) (j:=j.val) hL (by decide) R E tilt certified105_0
    (H 105 (by decide) (by decide) tilt hUse) hs

theorem cell106_0 (H : MomentCaps) {N : ℕ} (hL : slab N=106) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified106_0.layers[j.val]! direction)).toReal ≤
      (certified106_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice106_0[j.val]!
  have hs := scalar106_0 j
  have hUse : tilt.val=0 ∨ 106≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice106_0[z.val]!).val=0 ∨ 106≤131) j
  exact probability_of_case (i:=70) (j:=j.val) hL (by decide) R E tilt certified106_0
    (H 106 (by decide) (by decide) tilt hUse) hs

theorem cell107_0 (H : MomentCaps) {N : ℕ} (hL : slab N=107) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified107_0.layers[j.val]! direction)).toReal ≤
      (certified107_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice107_0[j.val]!
  have hs := scalar107_0 j
  have hUse : tilt.val=0 ∨ 107≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice107_0[z.val]!).val=0 ∨ 107≤131) j
  exact probability_of_case (i:=71) (j:=j.val) hL (by decide) R E tilt certified107_0
    (H 107 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
