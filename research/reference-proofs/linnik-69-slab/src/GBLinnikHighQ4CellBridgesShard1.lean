import GBLinnikHighQ4ArchMomentCaps
import GBLinnikHighQ4NamedScalarBridge
namespace GBLinnikHighQ4
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ4Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem cell90_0 (H : MomentCaps) {N : ℕ} (hL : slab N=90) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified90_0.layers[j.val]! direction)).toReal ≤
      (certified90_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice90_0[j.val]!
  have hs := scalar90_0 j
  have hUse : tilt.val=0 ∨ 90≤139 := by
    have h : ∀ z : Fin 24, (choice90_0[z.val]!).val=0 ∨ 90≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=48) (j:=j.val) hL (by decide) R E tilt certified90_0
    (H 90 (by decide) (by decide) tilt hUse) hs

theorem cell90_1 (H : MomentCaps) {N : ℕ} (hL : slab N=90) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified90_1.layers[j.val]! direction)).toReal ≤
      (certified90_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice90_1[j.val]!
  have hs := scalar90_1 j
  have hUse : tilt.val=0 ∨ 90≤139 := by
    have h : ∀ z : Fin 24, (choice90_1[z.val]!).val=0 ∨ 90≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=49) (j:=j.val) hL (by decide) R E tilt certified90_1
    (H 90 (by decide) (by decide) tilt hUse) hs

theorem cell91_0 (H : MomentCaps) {N : ℕ} (hL : slab N=91) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified91_0.layers[j.val]! direction)).toReal ≤
      (certified91_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice91_0[j.val]!
  have hs := scalar91_0 j
  have hUse : tilt.val=0 ∨ 91≤139 := by
    have h : ∀ z : Fin 24, (choice91_0[z.val]!).val=0 ∨ 91≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=50) (j:=j.val) hL (by decide) R E tilt certified91_0
    (H 91 (by decide) (by decide) tilt hUse) hs

theorem cell91_1 (H : MomentCaps) {N : ℕ} (hL : slab N=91) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified91_1.layers[j.val]! direction)).toReal ≤
      (certified91_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice91_1[j.val]!
  have hs := scalar91_1 j
  have hUse : tilt.val=0 ∨ 91≤139 := by
    have h : ∀ z : Fin 24, (choice91_1[z.val]!).val=0 ∨ 91≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=51) (j:=j.val) hL (by decide) R E tilt certified91_1
    (H 91 (by decide) (by decide) tilt hUse) hs

theorem cell92_0 (H : MomentCaps) {N : ℕ} (hL : slab N=92) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified92_0.layers[j.val]! direction)).toReal ≤
      (certified92_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice92_0[j.val]!
  have hs := scalar92_0 j
  have hUse : tilt.val=0 ∨ 92≤139 := by
    have h : ∀ z : Fin 24, (choice92_0[z.val]!).val=0 ∨ 92≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=52) (j:=j.val) hL (by decide) R E tilt certified92_0
    (H 92 (by decide) (by decide) tilt hUse) hs

theorem cell92_1 (H : MomentCaps) {N : ℕ} (hL : slab N=92) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified92_1.layers[j.val]! direction)).toReal ≤
      (certified92_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice92_1[j.val]!
  have hs := scalar92_1 j
  have hUse : tilt.val=0 ∨ 92≤139 := by
    have h : ∀ z : Fin 24, (choice92_1[z.val]!).val=0 ∨ 92≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=53) (j:=j.val) hL (by decide) R E tilt certified92_1
    (H 92 (by decide) (by decide) tilt hUse) hs

theorem cell93_0 (H : MomentCaps) {N : ℕ} (hL : slab N=93) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified93_0.layers[j.val]! direction)).toReal ≤
      (certified93_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice93_0[j.val]!
  have hs := scalar93_0 j
  have hUse : tilt.val=0 ∨ 93≤139 := by
    have h : ∀ z : Fin 24, (choice93_0[z.val]!).val=0 ∨ 93≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=54) (j:=j.val) hL (by decide) R E tilt certified93_0
    (H 93 (by decide) (by decide) tilt hUse) hs

theorem cell93_1 (H : MomentCaps) {N : ℕ} (hL : slab N=93) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified93_1.layers[j.val]! direction)).toReal ≤
      (certified93_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice93_1[j.val]!
  have hs := scalar93_1 j
  have hUse : tilt.val=0 ∨ 93≤139 := by
    have h : ∀ z : Fin 24, (choice93_1[z.val]!).val=0 ∨ 93≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=55) (j:=j.val) hL (by decide) R E tilt certified93_1
    (H 93 (by decide) (by decide) tilt hUse) hs
end GBLinnikHighQ4
