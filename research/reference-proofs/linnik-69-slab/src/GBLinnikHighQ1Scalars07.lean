import GBLinnikHighQ1ScalarData
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikPolygon.Batch
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem scalar104_0 (j : Fin 25) :
    let b := certified104_0
    let q := choice104_0[j.val]!
    let a := witnesses104_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*102*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 104 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified104_0
      let q := choice104_0[j.val]!
      let a := witnesses104_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*102*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 104 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar105_0 (j : Fin 25) :
    let b := certified105_0
    let q := choice105_0[j.val]!
    let a := witnesses105_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*103*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 105 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified105_0
      let q := choice105_0[j.val]!
      let a := witnesses105_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*103*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 105 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar106_0 (j : Fin 25) :
    let b := certified106_0
    let q := choice106_0[j.val]!
    let a := witnesses106_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*104*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 106 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified106_0
      let q := choice106_0[j.val]!
      let a := witnesses106_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*104*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 106 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩
theorem scalar107_0 (j : Fin 25) :
    let b := certified107_0
    let q := choice107_0[j.val]!
    let a := witnesses107_0[j.val]!
    let e := b.eps[j.val]!
    let x := highTilt q*105*(b.layers[j.val]!.hs direction).c
    0≤e ∧ cmp (highCap 107 q) a x e := by
  have h : ∀ j : Fin 25,
      let b := certified107_0
      let q := choice107_0[j.val]!
      let a := witnesses107_0[j.val]!
      let e := b.eps[j.val]!
      let x := highTilt q*105*(b.layers[j.val]!.hs direction).c
      0≤e ∧ cmpInt (highCap 107 q) a x e := by decide +kernel
  exact ⟨(h j).1, cmp_of_int (h j).2⟩

end GBLinnikHighQ1
