import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux0_64_16Check
import GBLinnikHighQ5Aux0_64_18Check
import GBLinnikHighQ5S0_64
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_64_18Caps : List Nat := [42418073495732957395728494,86357818107498823610198774,175813614487458654019247397,357934417902243148685712764,728709669402676190085913302,1483562042722580868228725718]
theorem win0_64_18 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_64 18) win0_64_18Caps=true := by
  have split16 : body (w3 W0) v0_64 16=a0_64_16 := aux0_64_16
  have split18 : body (w3 W0) v0_64 18=a0_64_18 := (body_add _ _ 16 2).trans ((congrArg (fun u => body (w3 W0) u 2) split16).trans aux0_64_18)
  rw [split18]
  decide +kernel

end GBLinnikHighQ5
