import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar124_0 (j : Fin 25) :
    let b := certified124_0
    let q := choice124_0[j.val]!
    let a := witnesses124_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*122*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 124 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified124_0
      let q := choice124_0[j.val]!
      let a := witnesses124_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*122*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 124 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar125_0 (j : Fin 25) :
    let b := certified125_0
    let q := choice125_0[j.val]!
    let a := witnesses125_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*123*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 125 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified125_0
      let q := choice125_0[j.val]!
      let a := witnesses125_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*123*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 125 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar126_0 (j : Fin 25) :
    let b := certified126_0
    let q := choice126_0[j.val]!
    let a := witnesses126_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*124*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 126 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified126_0
      let q := choice126_0[j.val]!
      let a := witnesses126_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*124*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 126 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar127_0 (j : Fin 25) :
    let b := certified127_0
    let q := choice127_0[j.val]!
    let a := witnesses127_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*125*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 127 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified127_0
      let q := choice127_0[j.val]!
      let a := witnesses127_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*125*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 127 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
