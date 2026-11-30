import GBLinnikHighQ3S1_112
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_112_10Caps : List Nat := [4892543316826192908948909691798096325215,10290629338119483173714314618778536051171]
theorem win1_112_10 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_112 10) win1_112_10Caps=true := by decide +kernel

end GBLinnikHighQ3
