import GBLinnikHighQ3S0_80
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
import GBLinnikHighQ3S0_64
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step0_80 : vec (body (w3 W0) v0_64 16) v0_80=true := by decide +kernel

end GBLinnikHighQ3
