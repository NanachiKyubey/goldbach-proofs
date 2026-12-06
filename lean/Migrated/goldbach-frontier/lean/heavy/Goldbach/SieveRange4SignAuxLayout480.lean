import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `480, ..., 527` of `tableRows4` satisfy the layout check
(`6` kernel chunks, joined by `layout_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout480_c480 : layoutRange4 480 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout480_c488 : layoutRange4 488 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout480_c496 : layoutRange4 496 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout480_c504 : layoutRange4 504 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout480_c512 : layoutRange4 512 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout480_c520 : layoutRange4 520 8 = true := by
  decide +kernel

theorem layout480 : layoutRange4 480 48 = true := by
  have h1 := layout_join4 480 8 8 layout480_c480 layout480_c488
  have h2 := layout_join4 480 16 8 h1 layout480_c496
  have h3 := layout_join4 480 24 8 h2 layout480_c504
  have h4 := layout_join4 480 32 8 h3 layout480_c512
  have h5 := layout_join4 480 40 8 h4 layout480_c520
  exact h5

end Goldbach.SieveRange4Sign
