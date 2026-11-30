import GBLinnikShortQ1Prefix11KernelData
import GBLinnikShortQ1KernelW1
namespace GBLinnikShortQ1Raw.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check3 : checked (forward 512 31 (2^60) 37 49 (mid w1 26) (c49)) c75 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix11
