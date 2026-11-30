import GBLinnikHighQ3S0_128
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
import GBLinnikHighQ3S0_112
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_128 : vec (body (w3 W0) v0_112 16) v0_128=true := by decide +kernel

end GBLinnikHighQ3
