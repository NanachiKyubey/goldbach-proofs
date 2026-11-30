import GBLinnikHighQ3S1_80
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_80_12Caps : List Nat := [1005417300242137291976799528638,2114713280472525924854100063464,4447917535478938112802325260538,9355393392254567035102297080153]
theorem win1_80_12 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_80 12) win1_80_12Caps=true := by decide +kernel

end GBLinnikHighQ3
