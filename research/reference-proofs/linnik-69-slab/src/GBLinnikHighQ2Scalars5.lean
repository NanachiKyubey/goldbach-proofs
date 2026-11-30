import GBLinnikHighQ2ScalarData
namespace GBLinnikHighQ2
open GBLinnikHighQ2Actual GBLinnikPolygon.Batch
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar86_0 : ∀ j : Fin 24,
    let b := certified86_0
    let q := choice86_0[j.val]!
    let x := highTilt q*84*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 86 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar86_1 : ∀ j : Fin 24,
    let b := certified86_1
    let q := choice86_1[j.val]!
    let x := highTilt q*84*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 86 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar87_0 : ∀ j : Fin 24,
    let b := certified87_0
    let q := choice87_0[j.val]!
    let x := highTilt q*85*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 87 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar87_1 : ∀ j : Fin 24,
    let b := certified87_1
    let q := choice87_1[j.val]!
    let x := highTilt q*85*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 87 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar88_0 : ∀ j : Fin 24,
    let b := certified88_0
    let q := choice88_0[j.val]!
    let x := highTilt q*86*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 88 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar88_1 : ∀ j : Fin 24,
    let b := certified88_1
    let q := choice88_1[j.val]!
    let x := highTilt q*86*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 88 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar89_0 : ∀ j : Fin 24,
    let b := certified89_0
    let q := choice89_0[j.val]!
    let x := highTilt q*87*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 89 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar89_1 : ∀ j : Fin 24,
    let b := certified89_1
    let q := choice89_1[j.val]!
    let x := highTilt q*87*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 89 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
end GBLinnikHighQ2
