import GBLinnikHighQ3S1_96
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_96_12Caps : List Nat := [147515933444179106009258370032573587,310273990054445145490731445190532077,652607223661149990830456892696025056,1372645682092384336500927654042528546]
theorem win1_96_12 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_96 12) win1_96_12Caps=true := by decide +kernel

end GBLinnikHighQ3
