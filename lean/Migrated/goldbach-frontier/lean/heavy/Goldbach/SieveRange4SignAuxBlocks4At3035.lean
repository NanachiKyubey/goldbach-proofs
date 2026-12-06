import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `3035, ..., 3633` of `signBlocks4 4` pass the sign test
(`12` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3035 : signRange4 4 3035 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3082 : signRange4 4 3082 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3123 : signRange4 4 3123 55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3178 : signRange4 4 3178 63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3241 : signRange4 4 3241 59 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3300 : signRange4 4 3300 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3358 : signRange4 4 3358 56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3414 : signRange4 4 3414 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3465 : signRange4 4 3465 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3513 : signRange4 4 3513 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3559 : signRange4 4 3559 42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3035_c3601 : signRange4 4 3601 33 = true := by
  decide +kernel

theorem sign4At3035 : signRange4 4 3035 599 = true := by
  have h1 := sign_join4 4 3035 47 41 sign4At3035_c3035 sign4At3035_c3082
  have h2 := sign_join4 4 3035 88 55 h1 sign4At3035_c3123
  have h3 := sign_join4 4 3035 143 63 h2 sign4At3035_c3178
  have h4 := sign_join4 4 3035 206 59 h3 sign4At3035_c3241
  have h5 := sign_join4 4 3035 265 58 h4 sign4At3035_c3300
  have h6 := sign_join4 4 3035 323 56 h5 sign4At3035_c3358
  have h7 := sign_join4 4 3035 379 51 h6 sign4At3035_c3414
  have h8 := sign_join4 4 3035 430 48 h7 sign4At3035_c3465
  have h9 := sign_join4 4 3035 478 46 h8 sign4At3035_c3513
  have h10 := sign_join4 4 3035 524 42 h9 sign4At3035_c3559
  have h11 := sign_join4 4 3035 566 33 h10 sign4At3035_c3601
  exact h11

end Goldbach.SieveRange4Sign
