import GBLinnikWeilLastRowNatCore
namespace GBLinnikWeilLastRowNat
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row_42 : rowNat 42 := by decide +kernel
end GBLinnikWeilLastRowNat
