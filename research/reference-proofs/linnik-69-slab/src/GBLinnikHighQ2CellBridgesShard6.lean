import GBLinnikHighQ2ArchMomentCaps
import GBLinnikHighQ2NamedScalarBridge
namespace GBLinnikHighQ2
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ2Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem cell124_0 (H : MomentCaps) {N : ℕ} (hL : slab N=124) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified124_0.layers[j.val]! direction)).toReal ≤
      (certified124_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice124_0[j.val]!
  have hs := scalar124_0 j
  have hUse : tilt.val=0 ∨ 124≤116 := by
    have h : ∀ z : Fin 25, (choice124_0[z.val]!).val=0 ∨ 124≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=88) (j:=j.val) hL (by decide) R E tilt certified124_0
    (H 124 (by decide) (by decide) tilt hUse) hs

theorem cell125_0 (H : MomentCaps) {N : ℕ} (hL : slab N=125) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified125_0.layers[j.val]! direction)).toReal ≤
      (certified125_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice125_0[j.val]!
  have hs := scalar125_0 j
  have hUse : tilt.val=0 ∨ 125≤116 := by
    have h : ∀ z : Fin 25, (choice125_0[z.val]!).val=0 ∨ 125≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=89) (j:=j.val) hL (by decide) R E tilt certified125_0
    (H 125 (by decide) (by decide) tilt hUse) hs

theorem cell126_0 (H : MomentCaps) {N : ℕ} (hL : slab N=126) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified126_0.layers[j.val]! direction)).toReal ≤
      (certified126_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice126_0[j.val]!
  have hs := scalar126_0 j
  have hUse : tilt.val=0 ∨ 126≤116 := by
    have h : ∀ z : Fin 25, (choice126_0[z.val]!).val=0 ∨ 126≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=90) (j:=j.val) hL (by decide) R E tilt certified126_0
    (H 126 (by decide) (by decide) tilt hUse) hs

theorem cell127_0 (H : MomentCaps) {N : ℕ} (hL : slab N=127) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified127_0.layers[j.val]! direction)).toReal ≤
      (certified127_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice127_0[j.val]!
  have hs := scalar127_0 j
  have hUse : tilt.val=0 ∨ 127≤116 := by
    have h : ∀ z : Fin 25, (choice127_0[z.val]!).val=0 ∨ 127≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=91) (j:=j.val) hL (by decide) R E tilt certified127_0
    (H 127 (by decide) (by decide) tilt hUse) hs

theorem cell128_0 (H : MomentCaps) {N : ℕ} (hL : slab N=128) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified128_0.layers[j.val]! direction)).toReal ≤
      (certified128_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice128_0[j.val]!
  have hs := scalar128_0 j
  have hUse : tilt.val=0 ∨ 128≤116 := by
    have h : ∀ z : Fin 25, (choice128_0[z.val]!).val=0 ∨ 128≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=92) (j:=j.val) hL (by decide) R E tilt certified128_0
    (H 128 (by decide) (by decide) tilt hUse) hs

theorem cell129_0 (H : MomentCaps) {N : ℕ} (hL : slab N=129) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified129_0.layers[j.val]! direction)).toReal ≤
      (certified129_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice129_0[j.val]!
  have hs := scalar129_0 j
  have hUse : tilt.val=0 ∨ 129≤116 := by
    have h : ∀ z : Fin 25, (choice129_0[z.val]!).val=0 ∨ 129≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=93) (j:=j.val) hL (by decide) R E tilt certified129_0
    (H 129 (by decide) (by decide) tilt hUse) hs

theorem cell130_0 (H : MomentCaps) {N : ℕ} (hL : slab N=130) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified130_0.layers[j.val]! direction)).toReal ≤
      (certified130_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice130_0[j.val]!
  have hs := scalar130_0 j
  have hUse : tilt.val=0 ∨ 130≤116 := by
    have h : ∀ z : Fin 25, (choice130_0[z.val]!).val=0 ∨ 130≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=94) (j:=j.val) hL (by decide) R E tilt certified130_0
    (H 130 (by decide) (by decide) tilt hUse) hs

theorem cell131_0 (H : MomentCaps) {N : ℕ} (hL : slab N=131) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified131_0.layers[j.val]! direction)).toReal ≤
      (certified131_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice131_0[j.val]!
  have hs := scalar131_0 j
  have hUse : tilt.val=0 ∨ 131≤116 := by
    have h : ∀ z : Fin 25, (choice131_0[z.val]!).val=0 ∨ 131≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=95) (j:=j.val) hL (by decide) R E tilt certified131_0
    (H 131 (by decide) (by decide) tilt hUse) hs
end GBLinnikHighQ2
