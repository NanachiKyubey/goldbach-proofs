import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_0_16Check
import GBLinnikHighQ5S1_32
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
import GBLinnikHighQ5S1_0
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_32 : vec (body (w3 W1) v1_0 32) v1_32=true := by
  have split16 : body (w3 W1) v1_0 16=a1_0_16 := aux1_0_16
  rw [body_add (w3 W1) v1_0 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
