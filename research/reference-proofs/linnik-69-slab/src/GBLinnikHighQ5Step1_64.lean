import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_32_16Check
import GBLinnikHighQ5S1_64
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
import GBLinnikHighQ5S1_32
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_64 : vec (body (w3 W1) v1_32 32) v1_64=true := by
  have split16 : body (w3 W1) v1_32 16=a1_32_16 := aux1_32_16
  rw [body_add (w3 W1) v1_32 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
