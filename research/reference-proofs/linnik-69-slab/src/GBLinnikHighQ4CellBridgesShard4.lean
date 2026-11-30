import GBLinnikHighQ4ArchMomentCaps
import GBLinnikHighQ4NamedScalarBridge
namespace GBLinnikHighQ4
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ4Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem cell108_0 (H : MomentCaps) {N : ℕ} (hL : slab N=108) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified108_0.layers[j.val]! direction)).toReal ≤
      (certified108_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice108_0[j.val]!
  have hs := scalar108_0 j
  have hUse : tilt.val=0 ∨ 108≤139 := by
    have h : ∀ z : Fin 25, (choice108_0[z.val]!).val=0 ∨ 108≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=72) (j:=j.val) hL (by decide) R E tilt certified108_0
    (H 108 (by decide) (by decide) tilt hUse) hs

theorem cell109_0 (H : MomentCaps) {N : ℕ} (hL : slab N=109) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified109_0.layers[j.val]! direction)).toReal ≤
      (certified109_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice109_0[j.val]!
  have hs := scalar109_0 j
  have hUse : tilt.val=0 ∨ 109≤139 := by
    have h : ∀ z : Fin 25, (choice109_0[z.val]!).val=0 ∨ 109≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=73) (j:=j.val) hL (by decide) R E tilt certified109_0
    (H 109 (by decide) (by decide) tilt hUse) hs

theorem cell110_0 (H : MomentCaps) {N : ℕ} (hL : slab N=110) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified110_0.layers[j.val]! direction)).toReal ≤
      (certified110_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice110_0[j.val]!
  have hs := scalar110_0 j
  have hUse : tilt.val=0 ∨ 110≤139 := by
    have h : ∀ z : Fin 25, (choice110_0[z.val]!).val=0 ∨ 110≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=74) (j:=j.val) hL (by decide) R E tilt certified110_0
    (H 110 (by decide) (by decide) tilt hUse) hs

theorem cell111_0 (H : MomentCaps) {N : ℕ} (hL : slab N=111) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified111_0.layers[j.val]! direction)).toReal ≤
      (certified111_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice111_0[j.val]!
  have hs := scalar111_0 j
  have hUse : tilt.val=0 ∨ 111≤139 := by
    have h : ∀ z : Fin 25, (choice111_0[z.val]!).val=0 ∨ 111≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=75) (j:=j.val) hL (by decide) R E tilt certified111_0
    (H 111 (by decide) (by decide) tilt hUse) hs

theorem cell112_0 (H : MomentCaps) {N : ℕ} (hL : slab N=112) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified112_0.layers[j.val]! direction)).toReal ≤
      (certified112_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice112_0[j.val]!
  have hs := scalar112_0 j
  have hUse : tilt.val=0 ∨ 112≤139 := by
    have h : ∀ z : Fin 25, (choice112_0[z.val]!).val=0 ∨ 112≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=76) (j:=j.val) hL (by decide) R E tilt certified112_0
    (H 112 (by decide) (by decide) tilt hUse) hs

theorem cell113_0 (H : MomentCaps) {N : ℕ} (hL : slab N=113) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified113_0.layers[j.val]! direction)).toReal ≤
      (certified113_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice113_0[j.val]!
  have hs := scalar113_0 j
  have hUse : tilt.val=0 ∨ 113≤139 := by
    have h : ∀ z : Fin 25, (choice113_0[z.val]!).val=0 ∨ 113≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=77) (j:=j.val) hL (by decide) R E tilt certified113_0
    (H 113 (by decide) (by decide) tilt hUse) hs

theorem cell114_0 (H : MomentCaps) {N : ℕ} (hL : slab N=114) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified114_0.layers[j.val]! direction)).toReal ≤
      (certified114_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice114_0[j.val]!
  have hs := scalar114_0 j
  have hUse : tilt.val=0 ∨ 114≤139 := by
    have h : ∀ z : Fin 25, (choice114_0[z.val]!).val=0 ∨ 114≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=78) (j:=j.val) hL (by decide) R E tilt certified114_0
    (H 114 (by decide) (by decide) tilt hUse) hs

theorem cell115_0 (H : MomentCaps) {N : ℕ} (hL : slab N=115) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified115_0.layers[j.val]! direction)).toReal ≤
      (certified115_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice115_0[j.val]!
  have hs := scalar115_0 j
  have hUse : tilt.val=0 ∨ 115≤139 := by
    have h : ∀ z : Fin 25, (choice115_0[z.val]!).val=0 ∨ 115≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=79) (j:=j.val) hL (by decide) R E tilt certified115_0
    (H 115 (by decide) (by decide) tilt hUse) hs
end GBLinnikHighQ4
