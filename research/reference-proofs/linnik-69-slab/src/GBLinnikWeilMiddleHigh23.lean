import GBLinnikWeilMiddleHighCore
namespace GBLinnikWeilMiddleHigh
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_23 : rowOK 23 := by decide +kernel
end GBLinnikWeilMiddleHigh
