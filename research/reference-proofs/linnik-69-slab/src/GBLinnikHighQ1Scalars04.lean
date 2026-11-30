import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar94_0 (j : Fin 24) :
    let b := certified94_0
    let q := choice94_0[j.val]!
    let a := witnesses94_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*92*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 94 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified94_0
      let q := choice94_0[j.val]!
      let a := witnesses94_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*92*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 94 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar94_1 (j : Fin 24) :
    let b := certified94_1
    let q := choice94_1[j.val]!
    let a := witnesses94_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*92*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 94 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified94_1
      let q := choice94_1[j.val]!
      let a := witnesses94_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*92*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 94 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar95_0 (j : Fin 24) :
    let b := certified95_0
    let q := choice95_0[j.val]!
    let a := witnesses95_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*93*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 95 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified95_0
      let q := choice95_0[j.val]!
      let a := witnesses95_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*93*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 95 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar95_1 (j : Fin 24) :
    let b := certified95_1
    let q := choice95_1[j.val]!
    let a := witnesses95_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*93*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 95 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified95_1
      let q := choice95_1[j.val]!
      let a := witnesses95_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*93*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 95 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
