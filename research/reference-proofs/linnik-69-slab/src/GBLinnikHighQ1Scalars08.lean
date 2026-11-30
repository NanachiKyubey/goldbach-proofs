import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar108_0 (j : Fin 25) :
    let b := certified108_0
    let q := choice108_0[j.val]!
    let a := witnesses108_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*106*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 108 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified108_0
      let q := choice108_0[j.val]!
      let a := witnesses108_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*106*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 108 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar109_0 (j : Fin 25) :
    let b := certified109_0
    let q := choice109_0[j.val]!
    let a := witnesses109_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*107*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 109 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified109_0
      let q := choice109_0[j.val]!
      let a := witnesses109_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*107*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 109 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar110_0 (j : Fin 25) :
    let b := certified110_0
    let q := choice110_0[j.val]!
    let a := witnesses110_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*108*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 110 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified110_0
      let q := choice110_0[j.val]!
      let a := witnesses110_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*108*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 110 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar111_0 (j : Fin 25) :
    let b := certified111_0
    let q := choice111_0[j.val]!
    let a := witnesses111_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*109*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 111 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified111_0
      let q := choice111_0[j.val]!
      let a := witnesses111_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*109*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 111 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
