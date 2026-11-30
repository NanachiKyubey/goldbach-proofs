import GBLinnikHighQ3S1_96
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
import GBLinnikHighQ3S1_80
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_96 : vec (body (w3 W1) v1_80 16) v1_96=true := by decide +kernel

end GBLinnikHighQ3
