import GBLinnikWeilLastRowFastCore

namespace GBLinnikWeilLastRowFast
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_0 : rowOK 0 := by decide +kernel
#check verified_row_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_1 : rowOK 1 := by decide +kernel
#check verified_row_1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_2 : rowOK 2 := by decide +kernel
#check verified_row_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_3 : rowOK 3 := by decide +kernel
#check verified_row_3
end GBLinnikWeilLastRowFast
