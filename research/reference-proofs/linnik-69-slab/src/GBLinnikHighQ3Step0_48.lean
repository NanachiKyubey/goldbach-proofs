import GBLinnikHighQ3S0_48
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
import GBLinnikHighQ3S0_32
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_48 : vec (body (w3 W0) v0_32 16) v0_48=true := by decide +kernel

end GBLinnikHighQ3
