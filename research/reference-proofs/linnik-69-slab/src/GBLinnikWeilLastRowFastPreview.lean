import GBLinnikWeilLastRowFastCore

namespace GBLinnikWeilLastRowFast
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sample0 : rowOK 0 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sample18 : rowOK 18 := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sample63 : rowOK 63 := by decide +kernel
#print axioms sample0
#print axioms sample18
#print axioms sample63
end GBLinnikWeilLastRowFast
