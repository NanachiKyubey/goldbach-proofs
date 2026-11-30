import GBLinnikHighQ5ScalarInt
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar136_0 (j : Fin 26) :
    let b := certified136_0
    let q := choice136_0[j.val]!
    let x := highTilt q*(134:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 136 q) (anchor136_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 26,
      let b := certified136_0
      let q := choice136_0[j.val]!
      let x := highTilt q*(134:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 136 q) (anchor136_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar137_0 (j : Fin 26) :
    let b := certified137_0
    let q := choice137_0[j.val]!
    let x := highTilt q*(135:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 137 q) (anchor137_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 26,
      let b := certified137_0
      let q := choice137_0[j.val]!
      let x := highTilt q*(135:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 137 q) (anchor137_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar138_0 (j : Fin 26) :
    let b := certified138_0
    let q := choice138_0[j.val]!
    let x := highTilt q*(136:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 138 q) (anchor138_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 26,
      let b := certified138_0
      let q := choice138_0[j.val]!
      let x := highTilt q*(136:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 138 q) (anchor138_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar139_0 (j : Fin 26) :
    let b := certified139_0
    let q := choice139_0[j.val]!
    let x := highTilt q*(137:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 139 q) (anchor139_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 26,
      let b := certified139_0
      let q := choice139_0[j.val]!
      let x := highTilt q*(137:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 139 q) (anchor139_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ5
