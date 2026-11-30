import GBLinnikHighQ3S0_112
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_112_0Caps : List Nat := [3659825758731070731108,5683081087629477780385,8824849288410340000882,13703475980005448028098,21279145771497404848378,33042860550603066484200,51309890330724684547415,79675452051030958775500]
theorem win0_112_0 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_112 0) win0_112_0Caps=true := by decide +kernel

end GBLinnikHighQ3
