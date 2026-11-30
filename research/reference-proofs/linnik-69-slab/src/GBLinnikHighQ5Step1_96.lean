import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_64_16Check
import GBLinnikHighQ5S1_96
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
import GBLinnikHighQ5S1_64
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_96 : vec (body (w3 W1) v1_64 32) v1_96=true := by
  have split16 : body (w3 W1) v1_64 16=a1_64_16 := aux1_64_16
  rw [body_add (w3 W1) v1_64 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
