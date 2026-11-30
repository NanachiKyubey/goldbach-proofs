import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar128_0 (j : Fin 25) :
    let b := certified128_0
    let q := choice128_0[j.val]!
    let a := witnesses128_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*126*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 128 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified128_0
      let q := choice128_0[j.val]!
      let a := witnesses128_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*126*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 128 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar129_0 (j : Fin 25) :
    let b := certified129_0
    let q := choice129_0[j.val]!
    let a := witnesses129_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*127*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 129 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified129_0
      let q := choice129_0[j.val]!
      let a := witnesses129_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*127*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 129 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar130_0 (j : Fin 25) :
    let b := certified130_0
    let q := choice130_0[j.val]!
    let a := witnesses130_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*128*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 130 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified130_0
      let q := choice130_0[j.val]!
      let a := witnesses130_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*128*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 130 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar131_0 (j : Fin 25) :
    let b := certified131_0
    let q := choice131_0[j.val]!
    let a := witnesses131_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*129*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 131 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified131_0
      let q := choice131_0[j.val]!
      let a := witnesses131_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*129*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 131 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
