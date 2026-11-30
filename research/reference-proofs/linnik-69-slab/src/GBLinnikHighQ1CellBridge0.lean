import GBLinnikHighQ1MomentPack
import GBLinnikHighQ1Scalars00
import GBLinnikHighQ1Scalars01
namespace GBLinnikHighQ1
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikHighQ1Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cell86_0 (H : MomentCaps) {N : ℕ} (hL : slab N=86) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified86_0.layers[j.val]! direction)).toReal ≤
      (certified86_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice86_0[j.val]!
  have hs := scalar86_0 j
  have hUse : tilt.val=0 ∨ 86≤110 := by
    have h : ∀ z : Fin 24, (choice86_0[z.val]!).val=0 ∨ 86≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=40) (j:=j.val) hL (by decide) R E tilt
    (H 86 (by decide) (by decide) tilt hUse) hs

theorem cell86_1 (H : MomentCaps) {N : ℕ} (hL : slab N=86) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified86_1.layers[j.val]! direction)).toReal ≤
      (certified86_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice86_1[j.val]!
  have hs := scalar86_1 j
  have hUse : tilt.val=0 ∨ 86≤110 := by
    have h : ∀ z : Fin 24, (choice86_1[z.val]!).val=0 ∨ 86≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=41) (j:=j.val) hL (by decide) R E tilt
    (H 86 (by decide) (by decide) tilt hUse) hs

theorem cell87_0 (H : MomentCaps) {N : ℕ} (hL : slab N=87) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified87_0.layers[j.val]! direction)).toReal ≤
      (certified87_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice87_0[j.val]!
  have hs := scalar87_0 j
  have hUse : tilt.val=0 ∨ 87≤110 := by
    have h : ∀ z : Fin 24, (choice87_0[z.val]!).val=0 ∨ 87≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=42) (j:=j.val) hL (by decide) R E tilt
    (H 87 (by decide) (by decide) tilt hUse) hs

theorem cell87_1 (H : MomentCaps) {N : ℕ} (hL : slab N=87) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified87_1.layers[j.val]! direction)).toReal ≤
      (certified87_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice87_1[j.val]!
  have hs := scalar87_1 j
  have hUse : tilt.val=0 ∨ 87≤110 := by
    have h : ∀ z : Fin 24, (choice87_1[z.val]!).val=0 ∨ 87≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=43) (j:=j.val) hL (by decide) R E tilt
    (H 87 (by decide) (by decide) tilt hUse) hs

theorem cell88_0 (H : MomentCaps) {N : ℕ} (hL : slab N=88) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified88_0.layers[j.val]! direction)).toReal ≤
      (certified88_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice88_0[j.val]!
  have hs := scalar88_0 j
  have hUse : tilt.val=0 ∨ 88≤110 := by
    have h : ∀ z : Fin 24, (choice88_0[z.val]!).val=0 ∨ 88≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=44) (j:=j.val) hL (by decide) R E tilt
    (H 88 (by decide) (by decide) tilt hUse) hs

theorem cell88_1 (H : MomentCaps) {N : ℕ} (hL : slab N=88) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified88_1.layers[j.val]! direction)).toReal ≤
      (certified88_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice88_1[j.val]!
  have hs := scalar88_1 j
  have hUse : tilt.val=0 ∨ 88≤110 := by
    have h : ∀ z : Fin 24, (choice88_1[z.val]!).val=0 ∨ 88≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=45) (j:=j.val) hL (by decide) R E tilt
    (H 88 (by decide) (by decide) tilt hUse) hs

theorem cell89_0 (H : MomentCaps) {N : ℕ} (hL : slab N=89) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified89_0.layers[j.val]! direction)).toReal ≤
      (certified89_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice89_0[j.val]!
  have hs := scalar89_0 j
  have hUse : tilt.val=0 ∨ 89≤110 := by
    have h : ∀ z : Fin 24, (choice89_0[z.val]!).val=0 ∨ 89≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=46) (j:=j.val) hL (by decide) R E tilt
    (H 89 (by decide) (by decide) tilt hUse) hs

theorem cell89_1 (H : MomentCaps) {N : ℕ} (hL : slab N=89) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified89_1.layers[j.val]! direction)).toReal ≤
      (certified89_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice89_1[j.val]!
  have hs := scalar89_1 j
  have hUse : tilt.val=0 ∨ 89≤110 := by
    have h : ∀ z : Fin 24, (choice89_1[z.val]!).val=0 ∨ 89≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=47) (j:=j.val) hL (by decide) R E tilt
    (H 89 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ1
