import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux0_96_16Check
import GBLinnikHighQ5Aux0_96_24Check
import GBLinnikHighQ5S0_96
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_96_24Caps : List Nat := [22915963506899437702762193819399097371,46654283355743673317769149245272397772,94982797963295155221051817482429407773,193374154914252511799267523056593247647,393687777492232146069726890254255346446,801503580541749033929595425168768608651,1631770331966825732762662686428909814723,3322099444718300260695565597891829026940]
theorem win0_96_24 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_96 24) win0_96_24Caps=true := by
  have split16 : body (w3 W0) v0_96 16=a0_96_16 := aux0_96_16
  have split24 : body (w3 W0) v0_96 24=a0_96_24 := (body_add _ _ 16 8).trans ((congrArg (fun u => body (w3 W0) u 8) split16).trans aux0_96_24)
  rw [split24]
  decide +kernel

end GBLinnikHighQ5
