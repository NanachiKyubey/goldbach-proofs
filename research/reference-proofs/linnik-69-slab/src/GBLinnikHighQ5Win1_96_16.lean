import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_96_16Check
import GBLinnikHighQ5S1_96
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_96_16Caps : List Nat := [555750846841322451130,848440075008953494228,1295275690221075637672,1977439733149287356524,3018869211965429562274,4608773240858176418745,7036008953297198979761,10741561678957114166727]
theorem win1_96_16 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_96 16) win1_96_16Caps=true := by
  have split16 : body (w3 W1) v1_96 16=a1_96_16 := aux1_96_16
  rw [split16]
  decide +kernel

end GBLinnikHighQ5
