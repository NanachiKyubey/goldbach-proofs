import GBLinnikHighQ3S1_48
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
import GBLinnikHighQ3S1_32
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_48 : vec (body (w3 W1) v1_32 16) v1_48=true := by decide +kernel

end GBLinnikHighQ3
