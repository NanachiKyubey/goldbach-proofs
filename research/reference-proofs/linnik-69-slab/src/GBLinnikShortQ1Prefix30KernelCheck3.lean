import GBLinnikShortQ1Prefix30KernelData
import GBLinnikShortQ1KernelW3
namespace GBLinnikShortQ1Raw.Prefix30
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check3 : checked (forward 512 26 (2^60) 38 49 (mid w3 21) (c49)) c70 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix30
