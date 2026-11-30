import GBLinnikHighQ5Aux2_0_16
import GBLinnikHighQ5S2_0
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux2_0_16 : body (w3 W2) v2_0 16=a2_0_16 := by decide +kernel
end GBLinnikHighQ5
