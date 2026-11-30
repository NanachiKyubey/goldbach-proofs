import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar112_0 (j : Fin 25) :
    let b := certified112_0
    let q := choice112_0[j.val]!
    let a := witnesses112_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*110*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 112 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified112_0
      let q := choice112_0[j.val]!
      let a := witnesses112_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*110*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 112 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar113_0 (j : Fin 25) :
    let b := certified113_0
    let q := choice113_0[j.val]!
    let a := witnesses113_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*111*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 113 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified113_0
      let q := choice113_0[j.val]!
      let a := witnesses113_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*111*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 113 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar114_0 (j : Fin 25) :
    let b := certified114_0
    let q := choice114_0[j.val]!
    let a := witnesses114_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*112*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 114 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified114_0
      let q := choice114_0[j.val]!
      let a := witnesses114_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*112*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 114 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar115_0 (j : Fin 25) :
    let b := certified115_0
    let q := choice115_0[j.val]!
    let a := witnesses115_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*113*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 115 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified115_0
      let q := choice115_0[j.val]!
      let a := witnesses115_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*113*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 115 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
