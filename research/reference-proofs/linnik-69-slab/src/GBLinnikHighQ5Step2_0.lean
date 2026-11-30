import GBLinnikHighQ5S2_0
import GBLinnikHighQ5W2Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
theorem step2_0 : vec (start 11 W2 (w2 W2)) v2_0=true := by decide +kernel

end GBLinnikHighQ5
