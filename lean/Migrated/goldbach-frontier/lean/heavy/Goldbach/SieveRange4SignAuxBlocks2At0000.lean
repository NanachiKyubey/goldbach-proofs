import Goldbach.SieveRange4SignAuxPackedData

/-! Blocks `0, ..., 89` of `signBlocks4 2` pass the sign test
(one kernel chunk). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sign2At0000 : signRange4 2 0 90 = true := by
  decide +kernel

end Goldbach.SieveRange4Sign
