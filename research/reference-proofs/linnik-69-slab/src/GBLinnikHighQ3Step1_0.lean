import GBLinnikHighQ3S1_0
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step1_0 : vec (start 11 W1 (w2 W1)) v1_0=true := by decide +kernel

end GBLinnikHighQ3
