import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `240, ..., 287` of `tableRows4` satisfy the layout check
(one kernel chunk). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout240 : layoutRange4 240 48 = true := by
  decide +kernel

end Goldbach.SieveRange4Sign
