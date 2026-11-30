import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk15
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell136_0 (H : MomentCaps) {N : ℕ} (hL : slab N=136) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified136_0.layers[j.val]! direction)).toReal ≤
      (certified136_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice136_0[j.val]!
  have hs := scalar136_0 j
  have hUse : tilt.val=0 ∨ 136≤131 :=
    (by decide +kernel : ∀ z : Fin 26, (choice136_0[z.val]!).val=0 ∨ 136≤131) j
  exact probability_of_case (i:=100) (j:=j.val) hL (by decide) R E tilt certified136_0
    (H 136 (by decide) (by decide) tilt hUse) hs

theorem cell137_0 (H : MomentCaps) {N : ℕ} (hL : slab N=137) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified137_0.layers[j.val]! direction)).toReal ≤
      (certified137_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice137_0[j.val]!
  have hs := scalar137_0 j
  have hUse : tilt.val=0 ∨ 137≤131 :=
    (by decide +kernel : ∀ z : Fin 26, (choice137_0[z.val]!).val=0 ∨ 137≤131) j
  exact probability_of_case (i:=101) (j:=j.val) hL (by decide) R E tilt certified137_0
    (H 137 (by decide) (by decide) tilt hUse) hs

theorem cell138_0 (H : MomentCaps) {N : ℕ} (hL : slab N=138) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified138_0.layers[j.val]! direction)).toReal ≤
      (certified138_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice138_0[j.val]!
  have hs := scalar138_0 j
  have hUse : tilt.val=0 ∨ 138≤131 :=
    (by decide +kernel : ∀ z : Fin 26, (choice138_0[z.val]!).val=0 ∨ 138≤131) j
  exact probability_of_case (i:=102) (j:=j.val) hL (by decide) R E tilt certified138_0
    (H 138 (by decide) (by decide) tilt hUse) hs

theorem cell139_0 (H : MomentCaps) {N : ℕ} (hL : slab N=139) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified139_0.layers[j.val]! direction)).toReal ≤
      (certified139_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice139_0[j.val]!
  have hs := scalar139_0 j
  have hUse : tilt.val=0 ∨ 139≤131 :=
    (by decide +kernel : ∀ z : Fin 26, (choice139_0[z.val]!).val=0 ∨ 139≤131) j
  exact probability_of_case (i:=103) (j:=j.val) hL (by decide) R E tilt certified139_0
    (H 139 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
