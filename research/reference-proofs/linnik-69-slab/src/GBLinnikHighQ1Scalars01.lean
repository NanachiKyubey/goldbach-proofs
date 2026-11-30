import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar88_0 (j : Fin 24) :
    let b := certified88_0
    let q := choice88_0[j.val]!
    let a := witnesses88_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*86*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 88 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified88_0
      let q := choice88_0[j.val]!
      let a := witnesses88_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*86*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 88 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar88_1 (j : Fin 24) :
    let b := certified88_1
    let q := choice88_1[j.val]!
    let a := witnesses88_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*86*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 88 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified88_1
      let q := choice88_1[j.val]!
      let a := witnesses88_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*86*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 88 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar89_0 (j : Fin 24) :
    let b := certified89_0
    let q := choice89_0[j.val]!
    let a := witnesses89_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*87*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 89 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified89_0
      let q := choice89_0[j.val]!
      let a := witnesses89_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*87*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 89 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar89_1 (j : Fin 24) :
    let b := certified89_1
    let q := choice89_1[j.val]!
    let a := witnesses89_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*87*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 89 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified89_1
      let q := choice89_1[j.val]!
      let a := witnesses89_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*87*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 89 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
