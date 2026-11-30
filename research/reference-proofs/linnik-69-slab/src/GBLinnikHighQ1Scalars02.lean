import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar90_0 (j : Fin 24) :
    let b := certified90_0
    let q := choice90_0[j.val]!
    let a := witnesses90_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*88*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 90 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified90_0
      let q := choice90_0[j.val]!
      let a := witnesses90_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*88*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 90 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar90_1 (j : Fin 24) :
    let b := certified90_1
    let q := choice90_1[j.val]!
    let a := witnesses90_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*88*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 90 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified90_1
      let q := choice90_1[j.val]!
      let a := witnesses90_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*88*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 90 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar91_0 (j : Fin 24) :
    let b := certified91_0
    let q := choice91_0[j.val]!
    let a := witnesses91_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*89*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 91 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified91_0
      let q := choice91_0[j.val]!
      let a := witnesses91_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*89*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 91 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar91_1 (j : Fin 24) :
    let b := certified91_1
    let q := choice91_1[j.val]!
    let a := witnesses91_1[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*89*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 91 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified91_1
      let q := choice91_1[j.val]!
      let a := witnesses91_1[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*89*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 91 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
