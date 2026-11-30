import GBLinnikHighQ3ScalarInt
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem scalar108_0 (j : Fin 25) :
    let b := certified108_0
    let q := choice108_0[j.val]!
    let x := highTilt q*(106:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 108 q) (anchor108_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified108_0
      let q := choice108_0[j.val]!
      let x := highTilt q*(106:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 108 q) (anchor108_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar109_0 (j : Fin 25) :
    let b := certified109_0
    let q := choice109_0[j.val]!
    let x := highTilt q*(107:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 109 q) (anchor109_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified109_0
      let q := choice109_0[j.val]!
      let x := highTilt q*(107:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 109 q) (anchor109_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar110_0 (j : Fin 25) :
    let b := certified110_0
    let q := choice110_0[j.val]!
    let x := highTilt q*(108:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 110 q) (anchor110_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified110_0
      let q := choice110_0[j.val]!
      let x := highTilt q*(108:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 110 q) (anchor110_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

theorem scalar111_0 (j : Fin 25) :
    let b := certified111_0
    let q := choice111_0[j.val]!
    let x := highTilt q*(109:ℚ)*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 111 q) (anchor111_0[j.val]!) x b.eps[j.val]! := by
  have h : ∀ j : Fin 25,
      let b := certified111_0
      let q := choice111_0[j.val]!
      let x := highTilt q*(109:ℚ)*(b.layers[j.val]!.hs direction).c
      0≤b.eps[j.val]! ∧ cmpI (highCap 111 q) (anchor111_0[j.val]!) x b.eps[j.val]! := by
    decide +kernel
  exact ⟨(h j).1,cmpI_sound (h j).2⟩

end GBLinnikHighQ3
