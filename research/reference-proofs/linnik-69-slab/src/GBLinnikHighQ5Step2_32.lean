import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux2_0_16Check
import GBLinnikHighQ5S2_32
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
import GBLinnikHighQ5S2_0
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step2_32 : vec (body (w3 W2) v2_0 32) v2_32=true := by
  have split16 : body (w3 W2) v2_0 16=a2_0_16 := aux2_0_16
  rw [body_add (w3 W2) v2_0 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
