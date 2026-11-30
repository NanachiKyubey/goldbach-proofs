import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_96_16Check
import GBLinnikHighQ5S1_128
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
import GBLinnikHighQ5S1_96
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_128 : vec (body (w3 W1) v1_96 32) v1_128=true := by
  have split16 : body (w3 W1) v1_96 16=a1_96_16 := aux1_96_16
  rw [body_add (w3 W1) v1_96 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
