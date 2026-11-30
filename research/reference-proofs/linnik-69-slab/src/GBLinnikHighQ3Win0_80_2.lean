import GBLinnikHighQ3S0_80
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_80_2Caps : List Nat := [6757068885571595,10492565275741991,16293148682745161,25300457175274341,39287258453058854,61006356084816199]
theorem win0_80_2 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_80 2) win0_80_2Caps=true := by decide +kernel

end GBLinnikHighQ3
