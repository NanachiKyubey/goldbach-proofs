import GBLinnikHighQ5Aux1_32_16
import GBLinnikHighQ5S1_32
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux1_32_16 : body (w3 W1) v1_32 16=a1_32_16 := by decide +kernel
end GBLinnikHighQ5
