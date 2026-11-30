import GBLinnikHighQ3ScalarInt
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar132_0 (j : Fin 25) :
    let b := certified132_0
    let q := choice132_0[j.val]!
    let x := highTilt q*(130:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 132 q) (anchor132_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified132_0
      let q := choice132_0[j.val]!
      let x := highTilt q*(130:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 132 q) (anchor132_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar133_0 (j : Fin 25) :
    let b := certified133_0
    let q := choice133_0[j.val]!
    let x := highTilt q*(131:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 133 q) (anchor133_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified133_0
      let q := choice133_0[j.val]!
      let x := highTilt q*(131:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 133 q) (anchor133_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar134_0 (j : Fin 26) :
    let b := certified134_0
    let q := choice134_0[j.val]!
    let x := highTilt q*(132:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 134 q) (anchor134_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 26,
      let b := certified134_0
      let q := choice134_0[j.val]!
      let x := highTilt q*(132:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 134 q) (anchor134_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar135_0 (j : Fin 26) :
    let b := certified135_0
    let q := choice135_0[j.val]!
    let x := highTilt q*(133:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 135 q) (anchor135_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 26,
      let b := certified135_0
      let q := choice135_0[j.val]!
      let x := highTilt q*(133:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 135 q) (anchor135_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ3
