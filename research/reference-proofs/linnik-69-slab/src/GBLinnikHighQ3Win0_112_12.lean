import GBLinnikHighQ3S0_112
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_112_12Caps : List Nat := [719352566450165237392789,1117031066537501026456333]
theorem win0_112_12 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_112 12) win0_112_12Caps=true := by decide +kernel

end GBLinnikHighQ3
