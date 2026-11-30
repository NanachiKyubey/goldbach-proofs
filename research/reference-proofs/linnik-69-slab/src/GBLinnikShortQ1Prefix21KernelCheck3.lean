import GBLinnikShortQ1Prefix21KernelData
import GBLinnikShortQ1KernelW2
namespace GBLinnikShortQ1Raw.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check3 : checked (forward 512 31 (2^60) 37 49 (mid w2 26) (c49)) c75 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix21
