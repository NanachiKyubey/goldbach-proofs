import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `0, ..., 627` of `signBlocks4 6` pass the sign test
(`7` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0000 : signRange4 6 0 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0100 : signRange4 6 100 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0200 : signRange4 6 200 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0300 : signRange4 6 300 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0400 : signRange4 6 400 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0500 : signRange4 6 500 100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign6At0000_c0600 : signRange4 6 600 28 = true := by
  decide +kernel

theorem sign6At0000 : signRange4 6 0 628 = true := by
  have h1 := sign_join4 6 0 100 100 sign6At0000_c0000 sign6At0000_c0100
  have h2 := sign_join4 6 0 200 100 h1 sign6At0000_c0200
  have h3 := sign_join4 6 0 300 100 h2 sign6At0000_c0300
  have h4 := sign_join4 6 0 400 100 h3 sign6At0000_c0400
  have h5 := sign_join4 6 0 500 100 h4 sign6At0000_c0500
  have h6 := sign_join4 6 0 600 28 h5 sign6At0000_c0600
  exact h6

end Goldbach.SieveRange4Sign
