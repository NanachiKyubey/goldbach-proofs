import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `2415, ..., 3034` of `signBlocks4 4` pass the sign test
(`12` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2415 : signRange4 4 2415 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2463 : signRange4 4 2463 43 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2506 : signRange4 4 2506 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2546 : signRange4 4 2546 73 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2619 : signRange4 4 2619 66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2685 : signRange4 4 2685 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2739 : signRange4 4 2739 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2791 : signRange4 4 2791 53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2844 : signRange4 4 2844 55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2899 : signRange4 4 2899 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2950 : signRange4 4 2950 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At2415_c2998 : signRange4 4 2998 37 = true := by
  decide +kernel

theorem sign4At2415 : signRange4 4 2415 620 = true := by
  have h1 := sign_join4 4 2415 48 43 sign4At2415_c2415 sign4At2415_c2463
  have h2 := sign_join4 4 2415 91 40 h1 sign4At2415_c2506
  have h3 := sign_join4 4 2415 131 73 h2 sign4At2415_c2546
  have h4 := sign_join4 4 2415 204 66 h3 sign4At2415_c2619
  have h5 := sign_join4 4 2415 270 54 h4 sign4At2415_c2685
  have h6 := sign_join4 4 2415 324 52 h5 sign4At2415_c2739
  have h7 := sign_join4 4 2415 376 53 h6 sign4At2415_c2791
  have h8 := sign_join4 4 2415 429 55 h7 sign4At2415_c2844
  have h9 := sign_join4 4 2415 484 51 h8 sign4At2415_c2899
  have h10 := sign_join4 4 2415 535 48 h9 sign4At2415_c2950
  have h11 := sign_join4 4 2415 583 37 h10 sign4At2415_c2998
  exact h11

end Goldbach.SieveRange4Sign
