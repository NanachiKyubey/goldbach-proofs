import GBLinnikHighQ2ArchMomentCaps
import GBLinnikHighQ2NamedScalarBridge
namespace GBLinnikHighQ2
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ2Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem cell116_0 (H : MomentCaps) {N : ℕ} (hL : slab N=116) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified116_0.layers[j.val]! direction)).toReal ≤
      (certified116_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice116_0[j.val]!
  have hs := scalar116_0 j
  have hUse : tilt.val=0 ∨ 116≤116 := by
    have h : ∀ z : Fin 25, (choice116_0[z.val]!).val=0 ∨ 116≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=80) (j:=j.val) hL (by decide) R E tilt certified116_0
    (H 116 (by decide) (by decide) tilt hUse) hs

theorem cell117_0 (H : MomentCaps) {N : ℕ} (hL : slab N=117) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified117_0.layers[j.val]! direction)).toReal ≤
      (certified117_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice117_0[j.val]!
  have hs := scalar117_0 j
  have hUse : tilt.val=0 ∨ 117≤116 := by
    have h : ∀ z : Fin 25, (choice117_0[z.val]!).val=0 ∨ 117≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=81) (j:=j.val) hL (by decide) R E tilt certified117_0
    (H 117 (by decide) (by decide) tilt hUse) hs

theorem cell118_0 (H : MomentCaps) {N : ℕ} (hL : slab N=118) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified118_0.layers[j.val]! direction)).toReal ≤
      (certified118_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice118_0[j.val]!
  have hs := scalar118_0 j
  have hUse : tilt.val=0 ∨ 118≤116 := by
    have h : ∀ z : Fin 25, (choice118_0[z.val]!).val=0 ∨ 118≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=82) (j:=j.val) hL (by decide) R E tilt certified118_0
    (H 118 (by decide) (by decide) tilt hUse) hs

theorem cell119_0 (H : MomentCaps) {N : ℕ} (hL : slab N=119) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified119_0.layers[j.val]! direction)).toReal ≤
      (certified119_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice119_0[j.val]!
  have hs := scalar119_0 j
  have hUse : tilt.val=0 ∨ 119≤116 := by
    have h : ∀ z : Fin 25, (choice119_0[z.val]!).val=0 ∨ 119≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=83) (j:=j.val) hL (by decide) R E tilt certified119_0
    (H 119 (by decide) (by decide) tilt hUse) hs

theorem cell120_0 (H : MomentCaps) {N : ℕ} (hL : slab N=120) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified120_0.layers[j.val]! direction)).toReal ≤
      (certified120_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice120_0[j.val]!
  have hs := scalar120_0 j
  have hUse : tilt.val=0 ∨ 120≤116 := by
    have h : ∀ z : Fin 25, (choice120_0[z.val]!).val=0 ∨ 120≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=84) (j:=j.val) hL (by decide) R E tilt certified120_0
    (H 120 (by decide) (by decide) tilt hUse) hs

theorem cell121_0 (H : MomentCaps) {N : ℕ} (hL : slab N=121) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified121_0.layers[j.val]! direction)).toReal ≤
      (certified121_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice121_0[j.val]!
  have hs := scalar121_0 j
  have hUse : tilt.val=0 ∨ 121≤116 := by
    have h : ∀ z : Fin 25, (choice121_0[z.val]!).val=0 ∨ 121≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=85) (j:=j.val) hL (by decide) R E tilt certified121_0
    (H 121 (by decide) (by decide) tilt hUse) hs

theorem cell122_0 (H : MomentCaps) {N : ℕ} (hL : slab N=122) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified122_0.layers[j.val]! direction)).toReal ≤
      (certified122_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice122_0[j.val]!
  have hs := scalar122_0 j
  have hUse : tilt.val=0 ∨ 122≤116 := by
    have h : ∀ z : Fin 25, (choice122_0[z.val]!).val=0 ∨ 122≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=86) (j:=j.val) hL (by decide) R E tilt certified122_0
    (H 122 (by decide) (by decide) tilt hUse) hs

theorem cell123_0 (H : MomentCaps) {N : ℕ} (hL : slab N=123) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified123_0.layers[j.val]! direction)).toReal ≤
      (certified123_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice123_0[j.val]!
  have hs := scalar123_0 j
  have hUse : tilt.val=0 ∨ 123≤116 := by
    have h : ∀ z : Fin 25, (choice123_0[z.val]!).val=0 ∨ 123≤116 := by decide +kernel
    exact h j
  exact probability_of_case (i:=87) (j:=j.val) hL (by decide) R E tilt certified123_0
    (H 123 (by decide) (by decide) tilt hUse) hs
end GBLinnikHighQ2
