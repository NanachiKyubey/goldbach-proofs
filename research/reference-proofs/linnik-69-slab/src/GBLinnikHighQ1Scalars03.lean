import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar92_0 (j : Fin 24) :
    let b := certified92_0
    let q := choice92_0[j.val]!
    let a := witnesses92_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*90*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 92 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified92_0
      let q := choice92_0[j.val]!
      let a := witnesses92_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*90*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 92 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar92_1 (j : Fin 24) :
    let b := certified92_1
    let q := choice92_1[j.val]!
    let a := witnesses92_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*90*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 92 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified92_1
      let q := choice92_1[j.val]!
      let a := witnesses92_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*90*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 92 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar93_0 (j : Fin 24) :
    let b := certified93_0
    let q := choice93_0[j.val]!
    let a := witnesses93_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*91*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 93 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified93_0
      let q := choice93_0[j.val]!
      let a := witnesses93_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*91*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 93 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar93_1 (j : Fin 24) :
    let b := certified93_1
    let q := choice93_1[j.val]!
    let a := witnesses93_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*91*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 93 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified93_1
      let q := choice93_1[j.val]!
      let a := witnesses93_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*91*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 93 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
