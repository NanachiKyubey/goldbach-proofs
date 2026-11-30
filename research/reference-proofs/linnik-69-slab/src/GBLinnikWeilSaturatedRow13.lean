import GBLinnikWeilSaturatedRowCore
namespace GBLinnikWeilSaturatedRow
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_13 : rowOK 13 := by decide +kernel
end GBLinnikWeilSaturatedRow
