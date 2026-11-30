import GBLinnikHighQ3S1_32
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
import GBLinnikHighQ3S1_16
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_32 : vec (body (w3 W1) v1_16 16) v1_32=true := by decide +kernel

end GBLinnikHighQ3
