import GBLinnikHighQ3S0_96
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
import GBLinnikHighQ3S0_80
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_96 : vec (body (w3 W0) v0_80 16) v0_96=true := by decide +kernel

end GBLinnikHighQ3
