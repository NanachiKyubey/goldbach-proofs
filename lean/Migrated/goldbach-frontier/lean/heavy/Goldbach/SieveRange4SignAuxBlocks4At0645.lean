import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `645, ..., 1253` of `signBlocks4 4` pass the sign test
(`12` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0645 : signRange4 4 645 44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0689 : signRange4 4 689 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0736 : signRange4 4 736 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0784 : signRange4 4 784 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0831 : signRange4 4 831 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0877 : signRange4 4 877 45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0922 : signRange4 4 922 42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c0964 : signRange4 4 964 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c1039 : signRange4 4 1039 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c1086 : signRange4 4 1086 71 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c1157 : signRange4 4 1157 62 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At0645_c1219 : signRange4 4 1219 35 = true := by
  decide +kernel

theorem sign4At0645 : signRange4 4 645 609 = true := by
  have h1 := sign_join4 4 645 44 47 sign4At0645_c0645 sign4At0645_c0689
  have h2 := sign_join4 4 645 91 48 h1 sign4At0645_c0736
  have h3 := sign_join4 4 645 139 47 h2 sign4At0645_c0784
  have h4 := sign_join4 4 645 186 46 h3 sign4At0645_c0831
  have h5 := sign_join4 4 645 232 45 h4 sign4At0645_c0877
  have h6 := sign_join4 4 645 277 42 h5 sign4At0645_c0922
  have h7 := sign_join4 4 645 319 75 h6 sign4At0645_c0964
  have h8 := sign_join4 4 645 394 47 h7 sign4At0645_c1039
  have h9 := sign_join4 4 645 441 71 h8 sign4At0645_c1086
  have h10 := sign_join4 4 645 512 62 h9 sign4At0645_c1157
  have h11 := sign_join4 4 645 574 35 h10 sign4At0645_c1219
  exact h11

end Goldbach.SieveRange4Sign
