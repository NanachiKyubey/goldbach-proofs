import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_96_8Check
import GBLinnikHighQ5S1_96
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_96_8Caps : List Nat := [18834401875638253875,28753642418932660126,43896905227414931647,67015450228742564681,102309503471140306665,156191363079408008184,238450399151675396859,364031607248136266155]
theorem win1_96_8 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_96 8) win1_96_8Caps=true := by
  have split8 : body (w3 W1) v1_96 8=a1_96_8 := aux1_96_8
  rw [split8]
  decide +kernel

end GBLinnikHighQ5
