import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar132_0 (j : Fin 25) :
    let b := certified132_0
    let q := choice132_0[j.val]!
    let a := witnesses132_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*130*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 132 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified132_0
      let q := choice132_0[j.val]!
      let a := witnesses132_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*130*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 132 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar133_0 (j : Fin 25) :
    let b := certified133_0
    let q := choice133_0[j.val]!
    let a := witnesses133_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*131*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 133 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified133_0
      let q := choice133_0[j.val]!
      let a := witnesses133_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*131*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 133 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar134_0 (j : Fin 26) :
    let b := certified134_0
    let q := choice134_0[j.val]!
    let a := witnesses134_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*132*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 134 q) a x e := by
  have h : ∀ j : Fin 26,
      let b := certified134_0
      let q := choice134_0[j.val]!
      let a := witnesses134_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*132*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 134 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar135_0 (j : Fin 26) :
    let b := certified135_0
    let q := choice135_0[j.val]!
    let a := witnesses135_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*133*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 135 q) a x e := by
  have h : ∀ j : Fin 26,
      let b := certified135_0
      let q := choice135_0[j.val]!
      let a := witnesses135_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*133*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 135 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
