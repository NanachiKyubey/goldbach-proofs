import GBLinnikHighQ3S1_16
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
import GBLinnikHighQ3S1_0
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_16 : vec (body (w3 W1) v1_0 16) v1_16=true := by decide +kernel

end GBLinnikHighQ3
