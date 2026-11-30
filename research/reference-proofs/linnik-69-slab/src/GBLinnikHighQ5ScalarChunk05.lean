import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar96_0 (j : Fin 24) :
    let b := certified96_0
    let q := choice96_0[j.val]!
    let x := highTilt q*(94:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 96 q) (anchor96_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified96_0
      let q := choice96_0[j.val]!
      let x := highTilt q*(94:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 96 q) (anchor96_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar97_0 (j : Fin 24) :
    let b := certified97_0
    let q := choice97_0[j.val]!
    let x := highTilt q*(95:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 97 q) (anchor97_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified97_0
      let q := choice97_0[j.val]!
      let x := highTilt q*(95:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 97 q) (anchor97_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar98_0 (j : Fin 24) :
    let b := certified98_0
    let q := choice98_0[j.val]!
    let x := highTilt q*(96:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 98 q) (anchor98_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified98_0
      let q := choice98_0[j.val]!
      let x := highTilt q*(96:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 98 q) (anchor98_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar99_0 (j : Fin 24) :
    let b := certified99_0
    let q := choice99_0[j.val]!
    let x := highTilt q*(97:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 99 q) (anchor99_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified99_0
      let q := choice99_0[j.val]!
      let x := highTilt q*(97:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 99 q) (anchor99_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
