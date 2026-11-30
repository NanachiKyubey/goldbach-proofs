import GBLinnikHighQ3S0_32
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
import GBLinnikHighQ3S0_16
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_32 : vec (body (w3 W0) v0_16 16) v0_32=true := by decide +kernel

end GBLinnikHighQ3
