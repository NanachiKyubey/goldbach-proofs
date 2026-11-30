import GBLinnikHighQ5Aux2_64_16
import GBLinnikHighQ5S2_64
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux2_64_16 : body (w3 W2) v2_64 16=a2_64_16 := by decide +kernel
end GBLinnikHighQ5
