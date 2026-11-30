import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux2_64_16Check
import GBLinnikHighQ5Aux2_64_24Check
import GBLinnikHighQ5S2_64
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win2_64_24Caps : List Nat := [22093291219357774795789908132295996,53685062503269663599533147987185285,130450795252154394531026483122636095]
theorem win2_64_24 :
    check 11 W2 (w2 W2) (w3 W2) (body (w3 W2) v2_64 24) win2_64_24Caps=true := by
  have split16 : body (w3 W2) v2_64 16=a2_64_16 := aux2_64_16
  have split24 : body (w3 W2) v2_64 24=a2_64_24 := (body_add _ _ 16 8).trans ((congrArg (fun u => body (w3 W2) u 8) split16).trans aux2_64_24)
  rw [split24]
  decide +kernel

end GBLinnikHighQ5
