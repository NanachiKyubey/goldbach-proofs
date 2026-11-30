import GBLinnikWeilLastRowFastCore

namespace GBLinnikWeilLastRowFast
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_4 : rowOK 4 := by decide +kernel
#check verified_row_4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_5 : rowOK 5 := by decide +kernel
#check verified_row_5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_6 : rowOK 6 := by decide +kernel
#check verified_row_6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_7 : rowOK 7 := by decide +kernel
#check verified_row_7
end GBLinnikWeilLastRowFast
