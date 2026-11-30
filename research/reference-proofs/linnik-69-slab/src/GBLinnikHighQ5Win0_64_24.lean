import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux0_64_16Check
import GBLinnikHighQ5Aux0_64_24Check
import GBLinnikHighQ5S0_64
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_64_24Caps : List Nat := [3020348108882741725913554210,6149055174024575435083336712,12518718644710119122019470911,25486574243201388742336735871,51887547310405176164154576109,105636720694911573585710453928,215063528347099904178393305226,437843298426910951589667742108]
theorem win0_64_24 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_64 24) win0_64_24Caps=true := by
  have split16 : body (w3 W0) v0_64 16=a0_64_16 := aux0_64_16
  have split24 : body (w3 W0) v0_64 24=a0_64_24 := (body_add _ _ 16 8).trans ((congrArg (fun u => body (w3 W0) u 8) split16).trans aux0_64_24)
  rw [split24]
  decide +kernel

end GBLinnikHighQ5
