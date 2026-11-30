import GBLinnikHighQ5Aux1_96_24
import GBLinnikHighQ5Aux1_96_16
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux1_96_24 : body (w3 W1) a1_96_16 8=a1_96_24 := by decide +kernel
end GBLinnikHighQ5
