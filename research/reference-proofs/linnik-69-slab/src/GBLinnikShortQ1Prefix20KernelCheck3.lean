import GBLinnikShortQ1Prefix20KernelData
import GBLinnikShortQ1KernelW2
namespace GBLinnikShortQ1Raw.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check3 : checked (forward 512 26 (2^60) 38 49 (mid w2 21) (c49)) c70 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix20
