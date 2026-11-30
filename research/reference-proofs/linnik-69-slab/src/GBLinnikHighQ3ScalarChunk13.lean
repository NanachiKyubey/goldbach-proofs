import GBLinnikHighQ3ScalarInt
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar128_0 (j : Fin 25) :
    let b := certified128_0
    let q := choice128_0[j.val]!
    let x := highTilt q*(126:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 128 q) (anchor128_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified128_0
      let q := choice128_0[j.val]!
      let x := highTilt q*(126:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 128 q) (anchor128_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar129_0 (j : Fin 25) :
    let b := certified129_0
    let q := choice129_0[j.val]!
    let x := highTilt q*(127:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 129 q) (anchor129_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified129_0
      let q := choice129_0[j.val]!
      let x := highTilt q*(127:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 129 q) (anchor129_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar130_0 (j : Fin 25) :
    let b := certified130_0
    let q := choice130_0[j.val]!
    let x := highTilt q*(128:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 130 q) (anchor130_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified130_0
      let q := choice130_0[j.val]!
      let x := highTilt q*(128:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 130 q) (anchor130_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar131_0 (j : Fin 25) :
    let b := certified131_0
    let q := choice131_0[j.val]!
    let x := highTilt q*(129:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 131 q) (anchor131_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified131_0
      let q := choice131_0[j.val]!
      let x := highTilt q*(129:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 131 q) (anchor131_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ3
