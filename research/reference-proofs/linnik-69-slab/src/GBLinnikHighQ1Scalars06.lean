import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar100_0 (j : Fin 24) :
    let b := certified100_0
    let q := choice100_0[j.val]!
    let a := witnesses100_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*98*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 100 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified100_0
      let q := choice100_0[j.val]!
      let a := witnesses100_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*98*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 100 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar101_0 (j : Fin 24) :
    let b := certified101_0
    let q := choice101_0[j.val]!
    let a := witnesses101_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*99*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 101 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified101_0
      let q := choice101_0[j.val]!
      let a := witnesses101_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*99*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 101 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar102_0 (j : Fin 24) :
    let b := certified102_0
    let q := choice102_0[j.val]!
    let a := witnesses102_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*100*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 102 q) a x e := by
  have h : ∀ j : Fin 24,
      let b := certified102_0
      let q := choice102_0[j.val]!
      let a := witnesses102_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*100*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 102 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar103_0 (j : Fin 25) :
    let b := certified103_0
    let q := choice103_0[j.val]!
    let a := witnesses103_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*101*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 103 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified103_0
      let q := choice103_0[j.val]!
      let a := witnesses103_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*101*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 103 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
