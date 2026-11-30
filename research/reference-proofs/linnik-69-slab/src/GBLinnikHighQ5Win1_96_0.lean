import GBLinnikHighQ5S1_96
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_96_0Caps : List Nat := [638298170379471213,974461361506161907,1487666725114921316,2271154486514700061,3467270344983704248,5293327140302559058,8081086707630884223,12337035067593926694]
theorem win1_96_0 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_96 0) win1_96_0Caps=true := by decide +kernel

end GBLinnikHighQ5
