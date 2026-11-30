import GBLinnikHighQ3S1_112
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_112_14Caps : List Nat := [95755558820494313622437293644679411658781,201405553741943387115462482739305782644822]
theorem win1_112_14 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_112 14) win1_112_14Caps=true := by decide +kernel

end GBLinnikHighQ3
