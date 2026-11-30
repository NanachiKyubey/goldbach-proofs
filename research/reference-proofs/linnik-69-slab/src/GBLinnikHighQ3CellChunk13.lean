import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk13
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell128_0 (H : MomentCaps) {N : ℕ} (hL : slab N=128) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified128_0.layers[j.val]! direction)).toReal ≤
      (certified128_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice128_0[j.val]!
  have hs := scalar128_0 j
  have hUse : tilt.val=0 ∨ 128≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice128_0[z.val]!).val=0 ∨ 128≤131) j
  exact probability_of_case (i:=92) (j:=j.val) hL (by decide) R E tilt certified128_0
    (H 128 (by decide) (by decide) tilt hUse) hs

theorem cell129_0 (H : MomentCaps) {N : ℕ} (hL : slab N=129) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified129_0.layers[j.val]! direction)).toReal ≤
      (certified129_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice129_0[j.val]!
  have hs := scalar129_0 j
  have hUse : tilt.val=0 ∨ 129≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice129_0[z.val]!).val=0 ∨ 129≤131) j
  exact probability_of_case (i:=93) (j:=j.val) hL (by decide) R E tilt certified129_0
    (H 129 (by decide) (by decide) tilt hUse) hs

theorem cell130_0 (H : MomentCaps) {N : ℕ} (hL : slab N=130) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified130_0.layers[j.val]! direction)).toReal ≤
      (certified130_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice130_0[j.val]!
  have hs := scalar130_0 j
  have hUse : tilt.val=0 ∨ 130≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice130_0[z.val]!).val=0 ∨ 130≤131) j
  exact probability_of_case (i:=94) (j:=j.val) hL (by decide) R E tilt certified130_0
    (H 130 (by decide) (by decide) tilt hUse) hs

theorem cell131_0 (H : MomentCaps) {N : ℕ} (hL : slab N=131) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified131_0.layers[j.val]! direction)).toReal ≤
      (certified131_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice131_0[j.val]!
  have hs := scalar131_0 j
  have hUse : tilt.val=0 ∨ 131≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice131_0[z.val]!).val=0 ∨ 131≤131) j
  exact probability_of_case (i:=95) (j:=j.val) hL (by decide) R E tilt certified131_0
    (H 131 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
