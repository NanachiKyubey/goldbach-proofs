import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar116_0 (j : Fin 25) :
    let b := certified116_0
    let q := choice116_0[j.val]!
    let a := witnesses116_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*114*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 116 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified116_0
      let q := choice116_0[j.val]!
      let a := witnesses116_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*114*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 116 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar117_0 (j : Fin 25) :
    let b := certified117_0
    let q := choice117_0[j.val]!
    let a := witnesses117_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*115*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 117 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified117_0
      let q := choice117_0[j.val]!
      let a := witnesses117_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*115*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 117 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar118_0 (j : Fin 25) :
    let b := certified118_0
    let q := choice118_0[j.val]!
    let a := witnesses118_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*116*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 118 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified118_0
      let q := choice118_0[j.val]!
      let a := witnesses118_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*116*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 118 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar119_0 (j : Fin 25) :
    let b := certified119_0
    let q := choice119_0[j.val]!
    let a := witnesses119_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*117*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 119 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified119_0
      let q := choice119_0[j.val]!
      let a := witnesses119_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*117*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 119 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
