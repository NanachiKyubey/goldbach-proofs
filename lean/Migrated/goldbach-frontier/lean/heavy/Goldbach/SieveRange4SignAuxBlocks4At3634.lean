import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `3634, ..., 4533` of `signBlocks4 4` pass the sign test
(`11` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c3634 : signRange4 4 3634 60 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c3694 : signRange4 4 3694 66 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c3760 : signRange4 4 3760 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c3835 : signRange4 4 3835 88 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c3923 : signRange4 4 3923 65 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c3988 : signRange4 4 3988 54 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c4042 : signRange4 4 4042 109 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c4151 : signRange4 4 4151 143 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c4294 : signRange4 4 4294 53 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c4347 : signRange4 4 4347 136 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At3634_c4483 : signRange4 4 4483 51 = true := by
  decide +kernel

theorem sign4At3634 : signRange4 4 3634 900 = true := by
  have h1 := sign_join4 4 3634 60 66 sign4At3634_c3634 sign4At3634_c3694
  have h2 := sign_join4 4 3634 126 75 h1 sign4At3634_c3760
  have h3 := sign_join4 4 3634 201 88 h2 sign4At3634_c3835
  have h4 := sign_join4 4 3634 289 65 h3 sign4At3634_c3923
  have h5 := sign_join4 4 3634 354 54 h4 sign4At3634_c3988
  have h6 := sign_join4 4 3634 408 109 h5 sign4At3634_c4042
  have h7 := sign_join4 4 3634 517 143 h6 sign4At3634_c4151
  have h8 := sign_join4 4 3634 660 53 h7 sign4At3634_c4294
  have h9 := sign_join4 4 3634 713 136 h8 sign4At3634_c4347
  have h10 := sign_join4 4 3634 849 51 h9 sign4At3634_c4483
  exact h10

end Goldbach.SieveRange4Sign
