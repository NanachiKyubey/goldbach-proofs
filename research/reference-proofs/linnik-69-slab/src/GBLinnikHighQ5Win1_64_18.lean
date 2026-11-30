import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_64_16Check
import GBLinnikHighQ5Aux1_64_18Check
import GBLinnikHighQ5S1_64
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_64_18Caps : List Nat := [1708635914856871,2608498011767852,3982277263630099,6079564677357297,9281399707804052,14169498294053890]
theorem win1_64_18 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_64 18) win1_64_18Caps=true := by
  have split16 : body (w3 W1) v1_64 16=a1_64_16 := aux1_64_16
  have split18 : body (w3 W1) v1_64 18=a1_64_18 := (body_add _ _ 16 2).trans ((congrArg (fun u => body (w3 W1) u 2) split16).trans aux1_64_18)
  rw [split18]
  decide +kernel

end GBLinnikHighQ5
