import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar90_0 (j : Fin 24) :
    let b := certified90_0
    let q := choice90_0[j.val]!
    let x := highTilt q*(88:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 90 q) (anchor90_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified90_0
      let q := choice90_0[j.val]!
      let x := highTilt q*(88:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 90 q) (anchor90_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar90_1 (j : Fin 24) :
    let b := certified90_1
    let q := choice90_1[j.val]!
    let x := highTilt q*(88:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 90 q) (anchor90_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified90_1
      let q := choice90_1[j.val]!
      let x := highTilt q*(88:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 90 q) (anchor90_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar91_0 (j : Fin 24) :
    let b := certified91_0
    let q := choice91_0[j.val]!
    let x := highTilt q*(89:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 91 q) (anchor91_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified91_0
      let q := choice91_0[j.val]!
      let x := highTilt q*(89:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 91 q) (anchor91_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar91_1 (j : Fin 24) :
    let b := certified91_1
    let q := choice91_1[j.val]!
    let x := highTilt q*(89:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 91 q) (anchor91_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified91_1
      let q := choice91_1[j.val]!
      let x := highTilt q*(89:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 91 q) (anchor91_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
