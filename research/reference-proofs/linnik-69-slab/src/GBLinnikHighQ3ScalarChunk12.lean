import GBLinnikHighQ3ScalarInt
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar124_0 (j : Fin 25) :
    let b := certified124_0
    let q := choice124_0[j.val]!
    let x := highTilt q*(122:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 124 q) (anchor124_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified124_0
      let q := choice124_0[j.val]!
      let x := highTilt q*(122:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 124 q) (anchor124_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar125_0 (j : Fin 25) :
    let b := certified125_0
    let q := choice125_0[j.val]!
    let x := highTilt q*(123:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 125 q) (anchor125_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified125_0
      let q := choice125_0[j.val]!
      let x := highTilt q*(123:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 125 q) (anchor125_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar126_0 (j : Fin 25) :
    let b := certified126_0
    let q := choice126_0[j.val]!
    let x := highTilt q*(124:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 126 q) (anchor126_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified126_0
      let q := choice126_0[j.val]!
      let x := highTilt q*(124:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 126 q) (anchor126_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar127_0 (j : Fin 25) :
    let b := certified127_0
    let q := choice127_0[j.val]!
    let x := highTilt q*(125:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 127 q) (anchor127_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified127_0
      let q := choice127_0[j.val]!
      let x := highTilt q*(125:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 127 q) (anchor127_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ3
