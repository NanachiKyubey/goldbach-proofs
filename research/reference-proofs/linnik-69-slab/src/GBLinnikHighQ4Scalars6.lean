import GBLinnikHighQ4ScalarData
namespace GBLinnikHighQ4
open GBLinnikHighQ4Actual GBLinnikPolygon.Batch
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar90_0 : ∀ j : Fin 24,
    let b := certified90_0
    let q := choice90_0[j.val]!
    let x := highTilt q*88*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 90 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar90_1 : ∀ j : Fin 24,
    let b := certified90_1
    let q := choice90_1[j.val]!
    let x := highTilt q*88*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 90 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar91_0 : ∀ j : Fin 24,
    let b := certified91_0
    let q := choice91_0[j.val]!
    let x := highTilt q*89*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 91 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar91_1 : ∀ j : Fin 24,
    let b := certified91_1
    let q := choice91_1[j.val]!
    let x := highTilt q*89*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 91 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar92_0 : ∀ j : Fin 24,
    let b := certified92_0
    let q := choice92_0[j.val]!
    let x := highTilt q*90*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 92 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar92_1 : ∀ j : Fin 24,
    let b := certified92_1
    let q := choice92_1[j.val]!
    let x := highTilt q*90*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 92 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar93_0 : ∀ j : Fin 24,
    let b := certified93_0
    let q := choice93_0[j.val]!
    let x := highTilt q*91*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 93 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar93_1 : ∀ j : Fin 24,
    let b := certified93_1
    let q := choice93_1[j.val]!
    let x := highTilt q*91*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 93 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
end GBLinnikHighQ4
