import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar136_0 (j : Fin 26) :
    let b := certified136_0
    let q := choice136_0[j.val]!
    let a := witnesses136_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*134*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 136 q) a x e := by
  have h : ∀ j : Fin 26,
      let b := certified136_0
      let q := choice136_0[j.val]!
      let a := witnesses136_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*134*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 136 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar137_0 (j : Fin 26) :
    let b := certified137_0
    let q := choice137_0[j.val]!
    let a := witnesses137_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*135*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 137 q) a x e := by
  have h : ∀ j : Fin 26,
      let b := certified137_0
      let q := choice137_0[j.val]!
      let a := witnesses137_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*135*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 137 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar138_0 (j : Fin 26) :
    let b := certified138_0
    let q := choice138_0[j.val]!
    let a := witnesses138_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*136*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 138 q) a x e := by
  have h : ∀ j : Fin 26,
      let b := certified138_0
      let q := choice138_0[j.val]!
      let a := witnesses138_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*136*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 138 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar139_0 (j : Fin 26) :
    let b := certified139_0
    let q := choice139_0[j.val]!
    let a := witnesses139_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*137*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 139 q) a x e := by
  have h : ∀ j : Fin 26,
      let b := certified139_0
      let q := choice139_0[j.val]!
      let a := witnesses139_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*137*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 139 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
