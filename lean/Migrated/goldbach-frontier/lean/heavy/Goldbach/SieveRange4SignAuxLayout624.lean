import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `624, ..., 632` of `tableRows4` satisfy the layout check
(`2` kernel chunks, joined by `layout_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout624_c624 : layoutRange4 624 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout624_c632 : layoutRange4 632 1 = true := by
  decide +kernel

theorem layout624 : layoutRange4 624 9 = true := by
  have h1 := layout_join4 624 8 1 layout624_c624 layout624_c632
  exact h1

end Goldbach.SieveRange4Sign
