import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar96_0 (j : Fin 24) :
    let b := certified96_0
    let q := choice96_0[j.val]!
    let a := witnesses96_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*94*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 96 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified96_0
      let q := choice96_0[j.val]!
      let a := witnesses96_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*94*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 96 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar97_0 (j : Fin 24) :
    let b := certified97_0
    let q := choice97_0[j.val]!
    let a := witnesses97_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*95*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 97 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified97_0
      let q := choice97_0[j.val]!
      let a := witnesses97_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*95*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 97 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar98_0 (j : Fin 24) :
    let b := certified98_0
    let q := choice98_0[j.val]!
    let a := witnesses98_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*96*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 98 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified98_0
      let q := choice98_0[j.val]!
      let a := witnesses98_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*96*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 98 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar99_0 (j : Fin 24) :
    let b := certified99_0
    let q := choice99_0[j.val]!
    let a := witnesses99_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*97*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 99 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified99_0
      let q := choice99_0[j.val]!
      let a := witnesses99_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*97*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 99 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
