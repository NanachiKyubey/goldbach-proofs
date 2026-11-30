import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar86_0 (j : Fin 24) :
    let b := certified86_0
    let q := choice86_0[j.val]!
    let x := highTilt q*(84:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 86 q) (anchor86_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified86_0
      let q := choice86_0[j.val]!
      let x := highTilt q*(84:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 86 q) (anchor86_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar86_1 (j : Fin 24) :
    let b := certified86_1
    let q := choice86_1[j.val]!
    let x := highTilt q*(84:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 86 q) (anchor86_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified86_1
      let q := choice86_1[j.val]!
      let x := highTilt q*(84:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 86 q) (anchor86_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar87_0 (j : Fin 24) :
    let b := certified87_0
    let q := choice87_0[j.val]!
    let x := highTilt q*(85:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 87 q) (anchor87_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified87_0
      let q := choice87_0[j.val]!
      let x := highTilt q*(85:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 87 q) (anchor87_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar87_1 (j : Fin 24) :
    let b := certified87_1
    let q := choice87_1[j.val]!
    let x := highTilt q*(85:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 87 q) (anchor87_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified87_1
      let q := choice87_1[j.val]!
      let x := highTilt q*(85:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 87 q) (anchor87_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
