import GBLinnikHighQ3S1_64
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
import GBLinnikHighQ3S1_48
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_64 : vec (body (w3 W1) v1_48 16) v1_64=true := by decide +kernel

end GBLinnikHighQ3
