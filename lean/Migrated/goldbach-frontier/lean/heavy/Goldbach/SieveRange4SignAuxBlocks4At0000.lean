import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `0, ..., 644` of `signBlocks4 4` pass the sign test
(`12` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0000 : signRange4 4 0 99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0099 : signRange4 4 99 78 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0177 : signRange4 4 177 63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0240 : signRange4 4 240 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0288 : signRange4 4 288 57 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0345 : signRange4 4 345 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0394 : signRange4 4 394 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0434 : signRange4 4 434 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0479 : signRange4 4 479 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0520 : signRange4 4 520 44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0564 : signRange4 4 564 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0000_c0611 : signRange4 4 611 34 = true := by
  decide +kernel

theorem sign4At0000 : signRange4 4 0 645 = true := by
  have h1 := sign_join4 4 0 99 78 sign4At0000_c0000 sign4At0000_c0099
  have h2 := sign_join4 4 0 177 63 h1 sign4At0000_c0177
  have h3 := sign_join4 4 0 240 48 h2 sign4At0000_c0240
  have h4 := sign_join4 4 0 288 57 h3 sign4At0000_c0288
  have h5 := sign_join4 4 0 345 49 h4 sign4At0000_c0345
  have h6 := sign_join4 4 0 394 40 h5 sign4At0000_c0394
  have h7 := sign_join4 4 0 434 45 h6 sign4At0000_c0434
  have h8 := sign_join4 4 0 479 41 h7 sign4At0000_c0479
  have h9 := sign_join4 4 0 520 44 h8 sign4At0000_c0520
  have h10 := sign_join4 4 0 564 47 h9 sign4At0000_c0564
  have h11 := sign_join4 4 0 611 34 h10 sign4At0000_c0611
  exact h11

end Goldbach.SieveRange4Sign
