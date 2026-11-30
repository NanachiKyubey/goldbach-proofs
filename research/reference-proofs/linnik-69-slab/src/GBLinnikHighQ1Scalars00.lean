import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar86_0 (j : Fin 24) :
    let b := certified86_0
    let q := choice86_0[j.val]!
    let a := witnesses86_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*84*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 86 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified86_0
      let q := choice86_0[j.val]!
      let a := witnesses86_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*84*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 86 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar86_1 (j : Fin 24) :
    let b := certified86_1
    let q := choice86_1[j.val]!
    let a := witnesses86_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*84*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 86 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified86_1
      let q := choice86_1[j.val]!
      let a := witnesses86_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*84*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 86 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar87_0 (j : Fin 24) :
    let b := certified87_0
    let q := choice87_0[j.val]!
    let a := witnesses87_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*85*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 87 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified87_0
      let q := choice87_0[j.val]!
      let a := witnesses87_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*85*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 87 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar87_1 (j : Fin 24) :
    let b := certified87_1
    let q := choice87_1[j.val]!
    let a := witnesses87_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*85*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 87 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified87_1
      let q := choice87_1[j.val]!
      let a := witnesses87_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*85*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 87 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
