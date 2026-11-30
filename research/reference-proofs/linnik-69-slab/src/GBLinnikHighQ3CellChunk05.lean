import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk05
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell96_0 (H : MomentCaps) {N : ℕ} (hL : slab N=96) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified96_0.layers[j.val]! direction)).toReal ≤
      (certified96_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice96_0[j.val]!
  have hs := scalar96_0 j
  have hUse : tilt.val=0 ∨ 96≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice96_0[z.val]!).val=0 ∨ 96≤131) j
  exact probability_of_case (i:=60) (j:=j.val) hL (by decide) R E tilt certified96_0
    (H 96 (by decide) (by decide) tilt hUse) hs

theorem cell97_0 (H : MomentCaps) {N : ℕ} (hL : slab N=97) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified97_0.layers[j.val]! direction)).toReal ≤
      (certified97_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice97_0[j.val]!
  have hs := scalar97_0 j
  have hUse : tilt.val=0 ∨ 97≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice97_0[z.val]!).val=0 ∨ 97≤131) j
  exact probability_of_case (i:=61) (j:=j.val) hL (by decide) R E tilt certified97_0
    (H 97 (by decide) (by decide) tilt hUse) hs

theorem cell98_0 (H : MomentCaps) {N : ℕ} (hL : slab N=98) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified98_0.layers[j.val]! direction)).toReal ≤
      (certified98_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice98_0[j.val]!
  have hs := scalar98_0 j
  have hUse : tilt.val=0 ∨ 98≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice98_0[z.val]!).val=0 ∨ 98≤131) j
  exact probability_of_case (i:=62) (j:=j.val) hL (by decide) R E tilt certified98_0
    (H 98 (by decide) (by decide) tilt hUse) hs

theorem cell99_0 (H : MomentCaps) {N : ℕ} (hL : slab N=99) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified99_0.layers[j.val]! direction)).toReal ≤
      (certified99_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice99_0[j.val]!
  have hs := scalar99_0 j
  have hUse : tilt.val=0 ∨ 99≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice99_0[z.val]!).val=0 ∨ 99≤131) j
  exact probability_of_case (i:=63) (j:=j.val) hL (by decide) R E tilt certified99_0
    (H 99 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
