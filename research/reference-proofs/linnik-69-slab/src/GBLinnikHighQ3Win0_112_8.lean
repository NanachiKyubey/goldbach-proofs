import GBLinnikHighQ3S0_112
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_112_8Caps : List Nat := [123722300544970837648528,192119495871914988886834]
theorem win0_112_8 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_112 8) win0_112_8Caps=true := by decide +kernel

end GBLinnikHighQ3
