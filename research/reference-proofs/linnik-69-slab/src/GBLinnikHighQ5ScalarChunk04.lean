import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar94_0 (j : Fin 24) :
    let b := certified94_0
    let q := choice94_0[j.val]!
    let x := highTilt q*(92:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 94 q) (anchor94_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified94_0
      let q := choice94_0[j.val]!
      let x := highTilt q*(92:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 94 q) (anchor94_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar94_1 (j : Fin 24) :
    let b := certified94_1
    let q := choice94_1[j.val]!
    let x := highTilt q*(92:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 94 q) (anchor94_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified94_1
      let q := choice94_1[j.val]!
      let x := highTilt q*(92:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 94 q) (anchor94_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar95_0 (j : Fin 24) :
    let b := certified95_0
    let q := choice95_0[j.val]!
    let x := highTilt q*(93:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 95 q) (anchor95_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified95_0
      let q := choice95_0[j.val]!
      let x := highTilt q*(93:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 95 q) (anchor95_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar95_1 (j : Fin 24) :
    let b := certified95_1
    let q := choice95_1[j.val]!
    let x := highTilt q*(93:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 95 q) (anchor95_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified95_1
      let q := choice95_1[j.val]!
      let x := highTilt q*(93:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 95 q) (anchor95_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
