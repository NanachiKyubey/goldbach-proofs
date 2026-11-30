import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux0_32_16Check
import GBLinnikHighQ5S0_64
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
import GBLinnikHighQ5S0_32
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_64 : vec (body (w3 W0) v0_32 32) v0_64=true := by
  have split16 : body (w3 W0) v0_32 16=a0_32_16 := aux0_32_16
  rw [body_add (w3 W0) v0_32 16 16,split16]
  decide +kernel

end GBLinnikHighQ5
