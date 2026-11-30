import GBLinnikHighQ5Aux0_96_16
import GBLinnikHighQ5S0_96
import GBLinnikHighQ5W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux0_96_16 : body (w3 W0) v0_96 16=a0_96_16 := by decide +kernel
end GBLinnikHighQ5
