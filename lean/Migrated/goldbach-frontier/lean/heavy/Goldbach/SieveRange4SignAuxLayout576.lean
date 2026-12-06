import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `576, ..., 623` of `tableRows4` satisfy the layout check
(`6` kernel chunks, joined by `layout_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout576_c576 : layoutRange4 576 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout576_c584 : layoutRange4 584 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout576_c592 : layoutRange4 592 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout576_c600 : layoutRange4 600 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout576_c608 : layoutRange4 608 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout576_c616 : layoutRange4 616 8 = true := by
  decide +kernel

theorem layout576 : layoutRange4 576 48 = true := by
  have h1 := layout_join4 576 8 8 layout576_c576 layout576_c584
  have h2 := layout_join4 576 16 8 h1 layout576_c592
  have h3 := layout_join4 576 24 8 h2 layout576_c600
  have h4 := layout_join4 576 32 8 h3 layout576_c608
  have h5 := layout_join4 576 40 8 h4 layout576_c616
  exact h5

end Goldbach.SieveRange4Sign
