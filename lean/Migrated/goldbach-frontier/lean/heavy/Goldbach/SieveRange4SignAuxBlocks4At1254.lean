import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `1254, ..., 1792` of `signBlocks4 4` pass the sign test
(`12` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1254 : signRange4 4 1254 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1303 : signRange4 4 1303 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1348 : signRange4 4 1348 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1388 : signRange4 4 1388 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1433 : signRange4 4 1433 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1479 : signRange4 4 1479 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1524 : signRange4 4 1524 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1574 : signRange4 4 1574 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1621 : signRange4 4 1621 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1669 : signRange4 4 1669 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1714 : signRange4 4 1714 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1254_c1759 : signRange4 4 1759 34 = true := by
  decide +kernel

theorem sign4At1254 : signRange4 4 1254 539 = true := by
  have h1 := sign_join4 4 1254 49 45 sign4At1254_c1254 sign4At1254_c1303
  have h2 := sign_join4 4 1254 94 40 h1 sign4At1254_c1348
  have h3 := sign_join4 4 1254 134 45 h2 sign4At1254_c1388
  have h4 := sign_join4 4 1254 179 46 h3 sign4At1254_c1433
  have h5 := sign_join4 4 1254 225 45 h4 sign4At1254_c1479
  have h6 := sign_join4 4 1254 270 50 h5 sign4At1254_c1524
  have h7 := sign_join4 4 1254 320 47 h6 sign4At1254_c1574
  have h8 := sign_join4 4 1254 367 48 h7 sign4At1254_c1621
  have h9 := sign_join4 4 1254 415 45 h8 sign4At1254_c1669
  have h10 := sign_join4 4 1254 460 45 h9 sign4At1254_c1714
  have h11 := sign_join4 4 1254 505 34 h10 sign4At1254_c1759
  exact h11

end Goldbach.SieveRange4Sign
