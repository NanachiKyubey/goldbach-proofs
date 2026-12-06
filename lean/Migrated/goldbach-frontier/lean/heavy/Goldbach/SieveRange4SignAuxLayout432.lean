import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `432, ..., 479` of `tableRows4` satisfy the layout check
(`6` kernel chunks, joined by `layout_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout432_c432 : layoutRange4 432 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout432_c440 : layoutRange4 440 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout432_c448 : layoutRange4 448 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout432_c456 : layoutRange4 456 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout432_c464 : layoutRange4 464 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout432_c472 : layoutRange4 472 8 = true := by
  decide +kernel

theorem layout432 : layoutRange4 432 48 = true := by
  have h1 := layout_join4 432 8 8 layout432_c432 layout432_c440
  have h2 := layout_join4 432 16 8 h1 layout432_c448
  have h3 := layout_join4 432 24 8 h2 layout432_c456
  have h4 := layout_join4 432 32 8 h3 layout432_c464
  have h5 := layout_join4 432 40 8 h4 layout432_c472
  exact h5

end Goldbach.SieveRange4Sign
