import Goldbach.SieveRange4SignAuxTableData

/-! Tiles `384, ..., 431` of `tableRows4` satisfy the layout check
(`5` kernel chunks, joined by `layout_join4`). -/

/- Kernel checks on one thread, so that freed memory is reused between chunks. -/
set_option Elab.async false

namespace Goldbach.SieveRange4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout384_c384 : layoutRange4 384 18 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout384_c402 : layoutRange4 402 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout384_c410 : layoutRange4 410 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout384_c418 : layoutRange4 418 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout384_c426 : layoutRange4 426 6 = true := by
  decide +kernel

theorem layout384 : layoutRange4 384 48 = true := by
  have h1 := layout_join4 384 18 8 layout384_c384 layout384_c402
  have h2 := layout_join4 384 26 8 h1 layout384_c410
  have h3 := layout_join4 384 34 8 h2 layout384_c418
  have h4 := layout_join4 384 42 6 h3 layout384_c426
  exact h4

end Goldbach.SieveRange4Sign
