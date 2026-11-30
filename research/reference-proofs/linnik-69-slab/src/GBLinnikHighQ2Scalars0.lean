import GBLinnikHighQ2ScalarData
namespace GBLinnikHighQ2
open GBLinnikHighQ2Actual GBLinnikPolygon.Batch
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar100_0 : ∀ j : Fin 24,
    let b := certified100_0
    let q := choice100_0[j.val]!
    let x := highTilt q*98*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 100 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar101_0 : ∀ j : Fin 24,
    let b := certified101_0
    let q := choice101_0[j.val]!
    let x := highTilt q*99*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 101 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar102_0 : ∀ j : Fin 24,
    let b := certified102_0
    let q := choice102_0[j.val]!
    let x := highTilt q*100*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 102 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar103_0 : ∀ j : Fin 25,
    let b := certified103_0
    let q := choice103_0[j.val]!
    let x := highTilt q*101*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 103 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar104_0 : ∀ j : Fin 25,
    let b := certified104_0
    let q := choice104_0[j.val]!
    let x := highTilt q*102*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 104 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar105_0 : ∀ j : Fin 25,
    let b := certified105_0
    let q := choice105_0[j.val]!
    let x := highTilt q*103*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 105 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar106_0 : ∀ j : Fin 25,
    let b := certified106_0
    let q := choice106_0[j.val]!
    let x := highTilt q*104*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 106 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalar107_0 : ∀ j : Fin 25,
    let b := certified107_0
    let q := choice107_0[j.val]!
    let x := highTilt q*105*(b.layers[j.val]!.hs direction).c
    0≤b.eps[j.val]! ∧ cmp (highCap 107 q) (approx x) x b.eps[j.val]! := by
  decide +kernel
end GBLinnikHighQ2
