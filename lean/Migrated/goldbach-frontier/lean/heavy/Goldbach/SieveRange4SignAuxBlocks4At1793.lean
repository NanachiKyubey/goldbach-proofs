import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `1793, ..., 2414` of `signBlocks4 4` pass the sign test
(`12` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c1793 : signRange4 4 1793 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c1833 : signRange4 4 1833 77 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c1910 : signRange4 4 1910 70 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c1980 : signRange4 4 1980 60 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2040 : signRange4 4 2040 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2090 : signRange4 4 2090 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2138 : signRange4 4 2138 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2186 : signRange4 4 2186 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2234 : signRange4 4 2234 51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2285 : signRange4 4 2285 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2335 : signRange4 4 2335 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At1793_c2382 : signRange4 4 2382 33 = true := by
  decide +kernel

theorem sign4At1793 : signRange4 4 1793 622 = true := by
  have h1 := sign_join4 4 1793 40 77 sign4At1793_c1793 sign4At1793_c1833
  have h2 := sign_join4 4 1793 117 70 h1 sign4At1793_c1910
  have h3 := sign_join4 4 1793 187 60 h2 sign4At1793_c1980
  have h4 := sign_join4 4 1793 247 50 h3 sign4At1793_c2040
  have h5 := sign_join4 4 1793 297 48 h4 sign4At1793_c2090
  have h6 := sign_join4 4 1793 345 48 h5 sign4At1793_c2138
  have h7 := sign_join4 4 1793 393 48 h6 sign4At1793_c2186
  have h8 := sign_join4 4 1793 441 51 h7 sign4At1793_c2234
  have h9 := sign_join4 4 1793 492 50 h8 sign4At1793_c2285
  have h10 := sign_join4 4 1793 542 47 h9 sign4At1793_c2335
  have h11 := sign_join4 4 1793 589 33 h10 sign4At1793_c2382
  exact h11

end Goldbach.SieveRange4Sign
