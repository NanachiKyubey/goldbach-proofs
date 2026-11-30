import GBLinnikHighQ3S0_112
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_112_14Caps : List Nat := [1734557522375845073686272,2693470121442548096252809]
theorem win0_112_14 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_112 14) win0_112_14Caps=true := by decide +kernel

end GBLinnikHighQ3
