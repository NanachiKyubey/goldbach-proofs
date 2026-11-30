import GBLinnikHighQ3S0_96
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_96_0Caps : List Nat := [3202473698552007854,4972891454672726698,7722046123156611575,11991011124933062866,18619980569488891986,28913631636398450226,44897903963683948239,69718733954142600890]
theorem win0_96_0 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_96 0) win0_96_0Caps=true := by decide +kernel

end GBLinnikHighQ3
