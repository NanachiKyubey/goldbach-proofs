import GBLinnikHighQ1MomentPack
import GBLinnikHighQ1Scalars06
import GBLinnikHighQ1Scalars07
namespace GBLinnikHighQ1
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikHighQ1Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cell100_0 (H : MomentCaps) {N : ℕ} (hL : slab N=100) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified100_0.layers[j.val]! direction)).toReal ≤
      (certified100_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice100_0[j.val]!
  have hs := scalar100_0 j
  have hUse : tilt.val=0 ∨ 100≤110 := by
    have h : ∀ z : Fin 24, (choice100_0[z.val]!).val=0 ∨ 100≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=64) (j:=j.val) hL (by decide) R E tilt
    (H 100 (by decide) (by decide) tilt hUse) hs

theorem cell101_0 (H : MomentCaps) {N : ℕ} (hL : slab N=101) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified101_0.layers[j.val]! direction)).toReal ≤
      (certified101_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice101_0[j.val]!
  have hs := scalar101_0 j
  have hUse : tilt.val=0 ∨ 101≤110 := by
    have h : ∀ z : Fin 24, (choice101_0[z.val]!).val=0 ∨ 101≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=65) (j:=j.val) hL (by decide) R E tilt
    (H 101 (by decide) (by decide) tilt hUse) hs

theorem cell102_0 (H : MomentCaps) {N : ℕ} (hL : slab N=102) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified102_0.layers[j.val]! direction)).toReal ≤
      (certified102_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice102_0[j.val]!
  have hs := scalar102_0 j
  have hUse : tilt.val=0 ∨ 102≤110 := by
    have h : ∀ z : Fin 24, (choice102_0[z.val]!).val=0 ∨ 102≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=66) (j:=j.val) hL (by decide) R E tilt
    (H 102 (by decide) (by decide) tilt hUse) hs

theorem cell103_0 (H : MomentCaps) {N : ℕ} (hL : slab N=103) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified103_0.layers[j.val]! direction)).toReal ≤
      (certified103_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice103_0[j.val]!
  have hs := scalar103_0 j
  have hUse : tilt.val=0 ∨ 103≤110 := by
    have h : ∀ z : Fin 25, (choice103_0[z.val]!).val=0 ∨ 103≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=67) (j:=j.val) hL (by decide) R E tilt
    (H 103 (by decide) (by decide) tilt hUse) hs

theorem cell104_0 (H : MomentCaps) {N : ℕ} (hL : slab N=104) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified104_0.layers[j.val]! direction)).toReal ≤
      (certified104_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice104_0[j.val]!
  have hs := scalar104_0 j
  have hUse : tilt.val=0 ∨ 104≤110 := by
    have h : ∀ z : Fin 25, (choice104_0[z.val]!).val=0 ∨ 104≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=68) (j:=j.val) hL (by decide) R E tilt
    (H 104 (by decide) (by decide) tilt hUse) hs

theorem cell105_0 (H : MomentCaps) {N : ℕ} (hL : slab N=105) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified105_0.layers[j.val]! direction)).toReal ≤
      (certified105_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice105_0[j.val]!
  have hs := scalar105_0 j
  have hUse : tilt.val=0 ∨ 105≤110 := by
    have h : ∀ z : Fin 25, (choice105_0[z.val]!).val=0 ∨ 105≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=69) (j:=j.val) hL (by decide) R E tilt
    (H 105 (by decide) (by decide) tilt hUse) hs

theorem cell106_0 (H : MomentCaps) {N : ℕ} (hL : slab N=106) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified106_0.layers[j.val]! direction)).toReal ≤
      (certified106_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice106_0[j.val]!
  have hs := scalar106_0 j
  have hUse : tilt.val=0 ∨ 106≤110 := by
    have h : ∀ z : Fin 25, (choice106_0[z.val]!).val=0 ∨ 106≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=70) (j:=j.val) hL (by decide) R E tilt
    (H 106 (by decide) (by decide) tilt hUse) hs

theorem cell107_0 (H : MomentCaps) {N : ℕ} (hL : slab N=107) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified107_0.layers[j.val]! direction)).toReal ≤
      (certified107_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice107_0[j.val]!
  have hs := scalar107_0 j
  have hUse : tilt.val=0 ∨ 107≤110 := by
    have h : ∀ z : Fin 25, (choice107_0[z.val]!).val=0 ∨ 107≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=71) (j:=j.val) hL (by decide) R E tilt
    (H 107 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ1
