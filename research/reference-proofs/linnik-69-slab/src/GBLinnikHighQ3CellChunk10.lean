import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk10
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell116_0 (H : MomentCaps) {N : ℕ} (hL : slab N=116) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified116_0.layers[j.val]! direction)).toReal ≤
      (certified116_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice116_0[j.val]!
  have hs := scalar116_0 j
  have hUse : tilt.val=0 ∨ 116≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice116_0[z.val]!).val=0 ∨ 116≤131) j
  exact probability_of_case (i:=80) (j:=j.val) hL (by decide) R E tilt certified116_0
    (H 116 (by decide) (by decide) tilt hUse) hs

theorem cell117_0 (H : MomentCaps) {N : ℕ} (hL : slab N=117) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified117_0.layers[j.val]! direction)).toReal ≤
      (certified117_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice117_0[j.val]!
  have hs := scalar117_0 j
  have hUse : tilt.val=0 ∨ 117≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice117_0[z.val]!).val=0 ∨ 117≤131) j
  exact probability_of_case (i:=81) (j:=j.val) hL (by decide) R E tilt certified117_0
    (H 117 (by decide) (by decide) tilt hUse) hs

theorem cell118_0 (H : MomentCaps) {N : ℕ} (hL : slab N=118) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified118_0.layers[j.val]! direction)).toReal ≤
      (certified118_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice118_0[j.val]!
  have hs := scalar118_0 j
  have hUse : tilt.val=0 ∨ 118≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice118_0[z.val]!).val=0 ∨ 118≤131) j
  exact probability_of_case (i:=82) (j:=j.val) hL (by decide) R E tilt certified118_0
    (H 118 (by decide) (by decide) tilt hUse) hs

theorem cell119_0 (H : MomentCaps) {N : ℕ} (hL : slab N=119) (j : Fin 25) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified119_0.layers[j.val]! direction)).toReal ≤
      (certified119_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice119_0[j.val]!
  have hs := scalar119_0 j
  have hUse : tilt.val=0 ∨ 119≤131 :=
    (by decide +kernel : ∀ z : Fin 25, (choice119_0[z.val]!).val=0 ∨ 119≤131) j
  exact probability_of_case (i:=83) (j:=j.val) hL (by decide) R E tilt certified119_0
    (H 119 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
