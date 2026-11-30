import GBLinnikHighQ1MomentPack
import GBLinnikHighQ1Scalars14
import GBLinnikHighQ1Scalars15
namespace GBLinnikHighQ1
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikHighQ1Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cell132_0 (H : MomentCaps) {N : ℕ} (hL : slab N=132) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified132_0.layers[j.val]! direction)).toReal ≤
      (certified132_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice132_0[j.val]!
  have hs := scalar132_0 j
  have hUse : tilt.val=0 ∨ 132≤110 := by
    have h : ∀ z : Fin 25, (choice132_0[z.val]!).val=0 ∨ 132≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=96) (j:=j.val) hL (by decide) R E tilt
    (H 132 (by decide) (by decide) tilt hUse) hs

theorem cell133_0 (H : MomentCaps) {N : ℕ} (hL : slab N=133) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified133_0.layers[j.val]! direction)).toReal ≤
      (certified133_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice133_0[j.val]!
  have hs := scalar133_0 j
  have hUse : tilt.val=0 ∨ 133≤110 := by
    have h : ∀ z : Fin 25, (choice133_0[z.val]!).val=0 ∨ 133≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=97) (j:=j.val) hL (by decide) R E tilt
    (H 133 (by decide) (by decide) tilt hUse) hs

theorem cell134_0 (H : MomentCaps) {N : ℕ} (hL : slab N=134) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified134_0.layers[j.val]! direction)).toReal ≤
      (certified134_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice134_0[j.val]!
  have hs := scalar134_0 j
  have hUse : tilt.val=0 ∨ 134≤110 := by
    have h : ∀ z : Fin 26, (choice134_0[z.val]!).val=0 ∨ 134≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=98) (j:=j.val) hL (by decide) R E tilt
    (H 134 (by decide) (by decide) tilt hUse) hs

theorem cell135_0 (H : MomentCaps) {N : ℕ} (hL : slab N=135) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified135_0.layers[j.val]! direction)).toReal ≤
      (certified135_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice135_0[j.val]!
  have hs := scalar135_0 j
  have hUse : tilt.val=0 ∨ 135≤110 := by
    have h : ∀ z : Fin 26, (choice135_0[z.val]!).val=0 ∨ 135≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=99) (j:=j.val) hL (by decide) R E tilt
    (H 135 (by decide) (by decide) tilt hUse) hs

theorem cell136_0 (H : MomentCaps) {N : ℕ} (hL : slab N=136) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified136_0.layers[j.val]! direction)).toReal ≤
      (certified136_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice136_0[j.val]!
  have hs := scalar136_0 j
  have hUse : tilt.val=0 ∨ 136≤110 := by
    have h : ∀ z : Fin 26, (choice136_0[z.val]!).val=0 ∨ 136≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=100) (j:=j.val) hL (by decide) R E tilt
    (H 136 (by decide) (by decide) tilt hUse) hs

theorem cell137_0 (H : MomentCaps) {N : ℕ} (hL : slab N=137) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified137_0.layers[j.val]! direction)).toReal ≤
      (certified137_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice137_0[j.val]!
  have hs := scalar137_0 j
  have hUse : tilt.val=0 ∨ 137≤110 := by
    have h : ∀ z : Fin 26, (choice137_0[z.val]!).val=0 ∨ 137≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=101) (j:=j.val) hL (by decide) R E tilt
    (H 137 (by decide) (by decide) tilt hUse) hs

theorem cell138_0 (H : MomentCaps) {N : ℕ} (hL : slab N=138) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified138_0.layers[j.val]! direction)).toReal ≤
      (certified138_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice138_0[j.val]!
  have hs := scalar138_0 j
  have hUse : tilt.val=0 ∨ 138≤110 := by
    have h : ∀ z : Fin 26, (choice138_0[z.val]!).val=0 ∨ 138≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=102) (j:=j.val) hL (by decide) R E tilt
    (H 138 (by decide) (by decide) tilt hUse) hs

theorem cell139_0 (H : MomentCaps) {N : ℕ} (hL : slab N=139) (j : Fin 26) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified139_0.layers[j.val]! direction)).toReal ≤
      (certified139_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice139_0[j.val]!
  have hs := scalar139_0 j
  have hUse : tilt.val=0 ∨ 139≤110 := by
    have h : ∀ z : Fin 26, (choice139_0[z.val]!).val=0 ∨ 139≤110 := by decide +kernel
    exact h j
  exact probability_of_scalar (i:=103) (j:=j.val) hL (by decide) R E tilt
    (H 139 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ1
