import GBLinnikHighQ4ScalarData
namespace GBLinnikHighQ4
open GBLinnikHighQ4Actual GBLinnikPolygon.Batch
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar132_0 : ∀ j : Fin 25,
    let b := certified132_0
    let q := choice132_0[j.val]!
    let x := highTilt q*130*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 132 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar133_0 : ∀ j : Fin 25,
    let b := certified133_0
    let q := choice133_0[j.val]!
    let x := highTilt q*131*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 133 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar134_0 : ∀ j : Fin 26,
    let b := certified134_0
    let q := choice134_0[j.val]!
    let x := highTilt q*132*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 134 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar135_0 : ∀ j : Fin 26,
    let b := certified135_0
    let q := choice135_0[j.val]!
    let x := highTilt q*133*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 135 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar136_0 : ∀ j : Fin 26,
    let b := certified136_0
    let q := choice136_0[j.val]!
    let x := highTilt q*134*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 136 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar137_0 : ∀ j : Fin 26,
    let b := certified137_0
    let q := choice137_0[j.val]!
    let x := highTilt q*135*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 137 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar138_0 : ∀ j : Fin 26,
    let b := certified138_0
    let q := choice138_0[j.val]!
    let x := highTilt q*136*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 138 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar139_0 : ∀ j : Fin 26,
    let b := certified139_0
    let q := choice139_0[j.val]!
    let x := highTilt q*137*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 139 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
end GBLinnikHighQ4
