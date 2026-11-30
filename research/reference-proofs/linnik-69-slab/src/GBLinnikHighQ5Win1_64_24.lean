import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_64_16Check
import GBLinnikHighQ5Aux1_64_24Check
import GBLinnikHighQ5S1_64
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_64_24Caps : List Nat := [21631940216925635,33024517277756428,50417056373321470,76969469959360555,117505855539873336,179390947783068641,273868158926759829,418102305469156163]
theorem win1_64_24 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_64 24) win1_64_24Caps=true := by
  have split16 : body (w3 W1) v1_64 16=a1_64_16 := aux1_64_16
  have split24 : body (w3 W1) v1_64 24=a1_64_24 := (body_add _ _ 16 8).trans ((congrArg (fun u => body (w3 W1) u 8) split16).trans aux1_64_24)
  rw [split24]
  decide +kernel

end GBLinnikHighQ5
