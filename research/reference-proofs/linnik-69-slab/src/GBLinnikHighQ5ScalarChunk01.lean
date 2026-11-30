import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar88_0 (j : Fin 24) :
    let b := certified88_0
    let q := choice88_0[j.val]!
    let x := highTilt q*(86:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 88 q) (anchor88_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified88_0
      let q := choice88_0[j.val]!
      let x := highTilt q*(86:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 88 q) (anchor88_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar88_1 (j : Fin 24) :
    let b := certified88_1
    let q := choice88_1[j.val]!
    let x := highTilt q*(86:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 88 q) (anchor88_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified88_1
      let q := choice88_1[j.val]!
      let x := highTilt q*(86:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 88 q) (anchor88_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar89_0 (j : Fin 24) :
    let b := certified89_0
    let q := choice89_0[j.val]!
    let x := highTilt q*(87:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 89 q) (anchor89_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified89_0
      let q := choice89_0[j.val]!
      let x := highTilt q*(87:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 89 q) (anchor89_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar89_1 (j : Fin 24) :
    let b := certified89_1
    let q := choice89_1[j.val]!
    let x := highTilt q*(87:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 89 q) (anchor89_1[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 24,
      let b := certified89_1
      let q := choice89_1[j.val]!
      let x := highTilt q*(87:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 89 q) (anchor89_1[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
