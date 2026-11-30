import GBLinnikHighQ5Aux2_64_24
import GBLinnikHighQ5Aux2_64_16
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
open GBLinnikPairKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem aux2_64_24 : body (w3 W2) a2_64_16 8=a2_64_24 := by decide +kernel
end GBLinnikHighQ5
