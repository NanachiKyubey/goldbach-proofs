import GBLinnikHighQ3ScalarInt
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar92_0 (j : Fin 24) :
    let b := certified92_0
    let q := choice92_0[j.val]!
    let x := highTilt q*(90:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 92 q) (anchor92_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified92_0
      let q := choice92_0[j.val]!
      let x := highTilt q*(90:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 92 q) (anchor92_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar92_1 (j : Fin 24) :
    let b := certified92_1
    let q := choice92_1[j.val]!
    let x := highTilt q*(90:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 92 q) (anchor92_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified92_1
      let q := choice92_1[j.val]!
      let x := highTilt q*(90:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 92 q) (anchor92_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar93_0 (j : Fin 24) :
    let b := certified93_0
    let q := choice93_0[j.val]!
    let x := highTilt q*(91:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 93 q) (anchor93_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified93_0
      let q := choice93_0[j.val]!
      let x := highTilt q*(91:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 93 q) (anchor93_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar93_1 (j : Fin 24) :
    let b := certified93_1
    let q := choice93_1[j.val]!
    let x := highTilt q*(91:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 93 q) (anchor93_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified93_1
      let q := choice93_1[j.val]!
      let x := highTilt q*(91:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 93 q) (anchor93_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ3
