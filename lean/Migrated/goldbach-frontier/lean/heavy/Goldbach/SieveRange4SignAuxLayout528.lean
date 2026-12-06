import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `528, ..., 575` of `tableRows4` satisfy the layout check
(`6` kernel chunks, joined by `layout_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout528_c528 : layoutRange4 528 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout528_c536 : layoutRange4 536 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout528_c544 : layoutRange4 544 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout528_c552 : layoutRange4 552 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout528_c560 : layoutRange4 560 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout528_c568 : layoutRange4 568 8 = true := by
  decide +kernel

theorem layout528 : layoutRange4 528 48 = true := by
  have h1 := layout_join4 528 8 8 layout528_c528 layout528_c536
  have h2 := layout_join4 528 16 8 h1 layout528_c544
  have h3 := layout_join4 528 24 8 h2 layout528_c552
  have h4 := layout_join4 528 32 8 h3 layout528_c560
  have h5 := layout_join4 528 40 8 h4 layout528_c568
  exact h5

end Goldbach.SieveRange4Sign
