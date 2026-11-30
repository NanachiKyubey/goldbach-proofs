import GBLinnikHighQ3S0_112
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_112_10Caps : List Nat := [298328600405592574523742,463253110086261461549539]
theorem win0_112_10 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_112 10) win0_112_10Caps=true := by decide +kernel

end GBLinnikHighQ3
