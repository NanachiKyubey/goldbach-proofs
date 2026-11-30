import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux0_96_16Check
import GBLinnikHighQ5S0_128
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
import GBLinnikHighQ5S0_96
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_128 : vec (body (w3 W0) v0_96 32) v0_128=true := by
  have split16 : body (w3 W0) v0_96 16=a0_96_16 := aux0_96_16
  rw [body_add (w3 W0) v0_96 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
