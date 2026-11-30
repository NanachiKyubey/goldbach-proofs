import GBLinnikHighQ4ScalarData
namespace GBLinnikHighQ4
open GBLinnikHighQ4Actual GBLinnikPolygon.Batch
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar94_0 : ∀ j : Fin 24,
    let b := certified94_0
    let q := choice94_0[j.val]!
    let x := highTilt q*92*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 94 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar94_1 : ∀ j : Fin 24,
    let b := certified94_1
    let q := choice94_1[j.val]!
    let x := highTilt q*92*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 94 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar95_0 : ∀ j : Fin 24,
    let b := certified95_0
    let q := choice95_0[j.val]!
    let x := highTilt q*93*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 95 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar95_1 : ∀ j : Fin 24,
    let b := certified95_1
    let q := choice95_1[j.val]!
    let x := highTilt q*93*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 95 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar96_0 : ∀ j : Fin 24,
    let b := certified96_0
    let q := choice96_0[j.val]!
    let x := highTilt q*94*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 96 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar97_0 : ∀ j : Fin 24,
    let b := certified97_0
    let q := choice97_0[j.val]!
    let x := highTilt q*95*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 97 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar98_0 : ∀ j : Fin 24,
    let b := certified98_0
    let q := choice98_0[j.val]!
    let x := highTilt q*96*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 98 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar99_0 : ∀ j : Fin 24,
    let b := certified99_0
    let q := choice99_0[j.val]!
    let x := highTilt q*97*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 99 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
end GBLinnikHighQ4
