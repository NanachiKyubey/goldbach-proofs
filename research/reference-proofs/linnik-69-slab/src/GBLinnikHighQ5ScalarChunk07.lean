import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar104_0 (j : Fin 25) :
    let b := certified104_0
    let q := choice104_0[j.val]!
    let x := highTilt q*(102:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 104 q) (anchor104_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified104_0
      let q := choice104_0[j.val]!
      let x := highTilt q*(102:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 104 q) (anchor104_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar105_0 (j : Fin 25) :
    let b := certified105_0
    let q := choice105_0[j.val]!
    let x := highTilt q*(103:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 105 q) (anchor105_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified105_0
      let q := choice105_0[j.val]!
      let x := highTilt q*(103:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 105 q) (anchor105_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar106_0 (j : Fin 25) :
    let b := certified106_0
    let q := choice106_0[j.val]!
    let x := highTilt q*(104:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 106 q) (anchor106_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified106_0
      let q := choice106_0[j.val]!
      let x := highTilt q*(104:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 106 q) (anchor106_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar107_0 (j : Fin 25) :
    let b := certified107_0
    let q := choice107_0[j.val]!
    let x := highTilt q*(105:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 107 q) (anchor107_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified107_0
      let q := choice107_0[j.val]!
      let x := highTilt q*(105:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 107 q) (anchor107_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
