import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `4534, ..., 5209` of `signBlocks4 4` pass the sign test
(`10` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4534 : signRange4 4 4534 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4584 : signRange4 4 4584 69 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4653 : signRange4 4 4653 59 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4712 : signRange4 4 4712 49 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4761 : signRange4 4 4761 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4811 : signRange4 4 4811 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4861 : signRange4 4 4861 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4909 : signRange4 4 4909 48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c4957 : signRange4 4 4957 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign4At4534_c5003 : signRange4 4 5003 207 = true := by
  decide +kernel

theorem sign4At4534 : signRange4 4 4534 676 = true := by
  have h1 := sign_join4 4 4534 50 69 sign4At4534_c4534 sign4At4534_c4584
  have h2 := sign_join4 4 4534 119 59 h1 sign4At4534_c4653
  have h3 := sign_join4 4 4534 178 49 h2 sign4At4534_c4712
  have h4 := sign_join4 4 4534 227 50 h3 sign4At4534_c4761
  have h5 := sign_join4 4 4534 277 50 h4 sign4At4534_c4811
  have h6 := sign_join4 4 4534 327 48 h5 sign4At4534_c4861
  have h7 := sign_join4 4 4534 375 48 h6 sign4At4534_c4909
  have h8 := sign_join4 4 4534 423 46 h7 sign4At4534_c4957
  have h9 := sign_join4 4 4534 469 207 h8 sign4At4534_c5003
  exact h9

end Goldbach.SieveRange4Sign
