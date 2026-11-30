import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar120_0 (j : Fin 25) :
    let b := certified120_0
    let q := choice120_0[j.val]!
    let x := highTilt q*(118:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 120 q) (anchor120_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified120_0
      let q := choice120_0[j.val]!
      let x := highTilt q*(118:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 120 q) (anchor120_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar121_0 (j : Fin 25) :
    let b := certified121_0
    let q := choice121_0[j.val]!
    let x := highTilt q*(119:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 121 q) (anchor121_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified121_0
      let q := choice121_0[j.val]!
      let x := highTilt q*(119:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 121 q) (anchor121_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar122_0 (j : Fin 25) :
    let b := certified122_0
    let q := choice122_0[j.val]!
    let x := highTilt q*(120:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 122 q) (anchor122_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified122_0
      let q := choice122_0[j.val]!
      let x := highTilt q*(120:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 122 q) (anchor122_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar123_0 (j : Fin 25) :
    let b := certified123_0
    let q := choice123_0[j.val]!
    let x := highTilt q*(121:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 123 q) (anchor123_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified123_0
      let q := choice123_0[j.val]!
      let x := highTilt q*(121:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 123 q) (anchor123_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
