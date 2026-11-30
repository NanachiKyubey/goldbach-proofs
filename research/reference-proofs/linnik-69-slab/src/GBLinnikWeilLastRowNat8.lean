import GBLinnikWeilLastRowNatCore
namespace GBLinnikWeilLastRowNat
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row_8 : rowNat 8 := by decide +kernel
end GBLinnikWeilLastRowNat
