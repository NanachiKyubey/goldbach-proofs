import GBLinnikHighQ4ArchMomentCaps
import GBLinnikHighQ4NamedScalarBridge
namespace GBLinnikHighQ4
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ4Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem cell94_0 (H : MomentCaps) {N : ℕ} (hL : slab N=94) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified94_0.layers[j.val]! direction)).toReal ≤
      (certified94_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice94_0[j.val]!
  have hs := scalar94_0 j
  have hUse : tilt.val=0 ∨ 94≤139 := by
    have h : ∀ z : Fin 24, (choice94_0[z.val]!).val=0 ∨ 94≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=56) (j:=j.val) hL (by decide) R E tilt certified94_0
    (H 94 (by decide) (by decide) tilt hUse) hs

theorem cell94_1 (H : MomentCaps) {N : ℕ} (hL : slab N=94) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified94_1.layers[j.val]! direction)).toReal ≤
      (certified94_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice94_1[j.val]!
  have hs := scalar94_1 j
  have hUse : tilt.val=0 ∨ 94≤139 := by
    have h : ∀ z : Fin 24, (choice94_1[z.val]!).val=0 ∨ 94≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=57) (j:=j.val) hL (by decide) R E tilt certified94_1
    (H 94 (by decide) (by decide) tilt hUse) hs

theorem cell95_0 (H : MomentCaps) {N : ℕ} (hL : slab N=95) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified95_0.layers[j.val]! direction)).toReal ≤
      (certified95_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice95_0[j.val]!
  have hs := scalar95_0 j
  have hUse : tilt.val=0 ∨ 95≤139 := by
    have h : ∀ z : Fin 24, (choice95_0[z.val]!).val=0 ∨ 95≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=58) (j:=j.val) hL (by decide) R E tilt certified95_0
    (H 95 (by decide) (by decide) tilt hUse) hs

theorem cell95_1 (H : MomentCaps) {N : ℕ} (hL : slab N=95) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified95_1.layers[j.val]! direction)).toReal ≤
      (certified95_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice95_1[j.val]!
  have hs := scalar95_1 j
  have hUse : tilt.val=0 ∨ 95≤139 := by
    have h : ∀ z : Fin 24, (choice95_1[z.val]!).val=0 ∨ 95≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=59) (j:=j.val) hL (by decide) R E tilt certified95_1
    (H 95 (by decide) (by decide) tilt hUse) hs

theorem cell96_0 (H : MomentCaps) {N : ℕ} (hL : slab N=96) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified96_0.layers[j.val]! direction)).toReal ≤
      (certified96_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice96_0[j.val]!
  have hs := scalar96_0 j
  have hUse : tilt.val=0 ∨ 96≤139 := by
    have h : ∀ z : Fin 24, (choice96_0[z.val]!).val=0 ∨ 96≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=60) (j:=j.val) hL (by decide) R E tilt certified96_0
    (H 96 (by decide) (by decide) tilt hUse) hs

theorem cell97_0 (H : MomentCaps) {N : ℕ} (hL : slab N=97) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified97_0.layers[j.val]! direction)).toReal ≤
      (certified97_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice97_0[j.val]!
  have hs := scalar97_0 j
  have hUse : tilt.val=0 ∨ 97≤139 := by
    have h : ∀ z : Fin 24, (choice97_0[z.val]!).val=0 ∨ 97≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=61) (j:=j.val) hL (by decide) R E tilt certified97_0
    (H 97 (by decide) (by decide) tilt hUse) hs

theorem cell98_0 (H : MomentCaps) {N : ℕ} (hL : slab N=98) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified98_0.layers[j.val]! direction)).toReal ≤
      (certified98_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice98_0[j.val]!
  have hs := scalar98_0 j
  have hUse : tilt.val=0 ∨ 98≤139 := by
    have h : ∀ z : Fin 24, (choice98_0[z.val]!).val=0 ∨ 98≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=62) (j:=j.val) hL (by decide) R E tilt certified98_0
    (H 98 (by decide) (by decide) tilt hUse) hs

theorem cell99_0 (H : MomentCaps) {N : ℕ} (hL : slab N=99) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified99_0.layers[j.val]! direction)).toReal ≤
      (certified99_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice99_0[j.val]!
  have hs := scalar99_0 j
  have hUse : tilt.val=0 ∨ 99≤139 := by
    have h : ∀ z : Fin 24, (choice99_0[z.val]!).val=0 ∨ 99≤139 := by decide +kernel
    exact h j
  exact probability_of_case (i:=63) (j:=j.val) hL (by decide) R E tilt certified99_0
    (H 99 (by decide) (by decide) tilt hUse) hs
end GBLinnikHighQ4
