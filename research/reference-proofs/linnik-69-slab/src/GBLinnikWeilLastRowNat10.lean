import GBLinnikWeilLastRowNatCore
namespace GBLinnikWeilLastRowNat
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row_10 : rowNat 10 := by decide +kernel
end GBLinnikWeilLastRowNat
