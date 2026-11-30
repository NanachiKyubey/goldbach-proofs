import GBLinnikHighQ3MomentCaps
import GBLinnikHighQ3NamedScalarBridge
import GBLinnikHighQ3ScalarChunk01
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs

theorem cell88_0 (H : MomentCaps) {N : ℕ} (hL : slab N=88) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified88_0.layers[j.val]! direction)).toReal ≤
      (certified88_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice88_0[j.val]!
  have hs := scalar88_0 j
  have hUse : tilt.val=0 ∨ 88≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice88_0[z.val]!).val=0 ∨ 88≤131) j
  exact probability_of_case (i:=44) (j:=j.val) hL (by decide) R E tilt certified88_0
    (H 88 (by decide) (by decide) tilt hUse) hs

theorem cell88_1 (H : MomentCaps) {N : ℕ} (hL : slab N=88) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified88_1.layers[j.val]! direction)).toReal ≤
      (certified88_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice88_1[j.val]!
  have hs := scalar88_1 j
  have hUse : tilt.val=0 ∨ 88≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice88_1[z.val]!).val=0 ∨ 88≤131) j
  exact probability_of_case (i:=45) (j:=j.val) hL (by decide) R E tilt certified88_1
    (H 88 (by decide) (by decide) tilt hUse) hs

theorem cell89_0 (H : MomentCaps) {N : ℕ} (hL : slab N=89) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified89_0.layers[j.val]! direction)).toReal ≤
      (certified89_0.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice89_0[j.val]!
  have hs := scalar89_0 j
  have hUse : tilt.val=0 ∨ 89≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice89_0[z.val]!).val=0 ∨ 89≤131) j
  exact probability_of_case (i:=46) (j:=j.val) hL (by decide) R E tilt certified89_0
    (H 89 (by decide) (by decide) tilt hUse) hs

theorem cell89_1 (H : MomentCaps) {N : ℕ} (hL : slab N=89) (j : Fin 24) (R : ℝ) (E : Set ℝ) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N certified89_1.layers[j.val]! direction)).toReal ≤
      (certified89_1.eps[j.val]!:ℝ)*probabilityWeight direction := by
  let tilt := choice89_1[j.val]!
  have hs := scalar89_1 j
  have hUse : tilt.val=0 ∨ 89≤131 :=
    (by decide +kernel : ∀ z : Fin 24, (choice89_1[z.val]!).val=0 ∨ 89≤131) j
  exact probability_of_case (i:=47) (j:=j.val) hL (by decide) R E tilt certified89_1
    (H 89 (by decide) (by decide) tilt hUse) hs

end GBLinnikHighQ3
