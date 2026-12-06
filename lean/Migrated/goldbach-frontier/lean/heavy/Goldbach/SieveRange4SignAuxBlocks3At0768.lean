import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `768, ..., 1388` of `signBlocks4 3` pass the sign test
(`2` kernel chunks, joined by `sign_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign3At0768_c0768 : signRange4 3 768 283 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign3At0768_c1051 : signRange4 3 1051 338 = true := by
  decide +kernel

theorem sign3At0768 : signRange4 3 768 621 = true := by
  have h1 := sign_join4 3 768 283 338 sign3At0768_c0768 sign3At0768_c1051
  exact h1

end Goldbach.SieveRange4Sign
