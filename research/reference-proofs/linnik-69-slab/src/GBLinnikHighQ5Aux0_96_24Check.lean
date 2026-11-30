import GBLinnikHighQ5Aux0_96_24
import GBLinnikHighQ5Aux0_96_16
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux0_96_24 : body (w3 W0) a0_96_16 8=a0_96_24 := by decide +kernel
end GBLinnikHighQ5
