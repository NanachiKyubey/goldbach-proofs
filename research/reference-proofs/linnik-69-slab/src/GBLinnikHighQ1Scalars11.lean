import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar120_0 (j : Fin 25) :
    let b := certified120_0
    let q := choice120_0[j.val]!
    let a := witnesses120_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*118*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 120 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified120_0
      let q := choice120_0[j.val]!
      let a := witnesses120_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*118*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 120 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar121_0 (j : Fin 25) :
    let b := certified121_0
    let q := choice121_0[j.val]!
    let a := witnesses121_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*119*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 121 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified121_0
      let q := choice121_0[j.val]!
      let a := witnesses121_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*119*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 121 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar122_0 (j : Fin 25) :
    let b := certified122_0
    let q := choice122_0[j.val]!
    let a := witnesses122_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*120*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 122 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified122_0
      let q := choice122_0[j.val]!
      let a := witnesses122_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*120*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 122 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar123_0 (j : Fin 25) :
    let b := certified123_0
    let q := choice123_0[j.val]!
    let a := witnesses123_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*121*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 123 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified123_0
      let q := choice123_0[j.val]!
      let a := witnesses123_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*121*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 123 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
