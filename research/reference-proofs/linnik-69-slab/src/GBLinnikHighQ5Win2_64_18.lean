import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux2_64_16Check
import GBLinnikHighQ5Aux2_64_18Check
import GBLinnikHighQ5S2_64
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win2_64_18Caps : List Nat := [107326523848934683398159579289248,260794650730353833603946510835230,633709978139056384658224157799335,1539865032893643299866133996226482,3741752087119441902515148391034092,9092171057305477554930731967872132]
theorem win2_64_18 :
    check 11 W2 (w2 W2) (w3 W2) (body (w3 W2) v2_64 18) win2_64_18Caps=true := by
  have split16 : body (w3 W2) v2_64 16=a2_64_16 := aux2_64_16
  have split18 : body (w3 W2) v2_64 18=a2_64_18 := (body_add _ _ 16 2).trans ((congrArg (fun u => body (w3 W2) u 2) split16).trans aux2_64_18)
  rw [split18]
  decide +kernel

end GBLinnikHighQ5
