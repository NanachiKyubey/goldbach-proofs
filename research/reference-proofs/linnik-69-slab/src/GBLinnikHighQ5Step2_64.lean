import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux2_32_16Check
import GBLinnikHighQ5S2_64
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
import GBLinnikHighQ5S2_32
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step2_64 : vec (body (w3 W2) v2_32 32) v2_64=true := by
  have split16 : body (w3 W2) v2_32 16=a2_32_16 := aux2_32_16
  rw [body_add (w3 W2) v2_32 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
