import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `0, ..., 767` of `signBlocks4 3` pass the sign test
(`2` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign3At0000_c0000 : signRange4 3 0 400 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign3At0000_c0400 : signRange4 3 400 368 = true := by
  decide +kernel

theorem sign3At0000 : signRange4 3 0 768 = true := by
  have h1 := sign_join4 3 0 400 368 sign3At0000_c0000 sign3At0000_c0400
  exact h1

end Goldbach.SieveRange4Sign
