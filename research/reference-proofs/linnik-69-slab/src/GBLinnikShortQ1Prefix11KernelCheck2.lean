import GBLinnikShortQ1Prefix11KernelData
import GBLinnikShortQ1KernelW1
namespace GBLinnikShortQ1Raw.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check2 : checked (forward 512 31 (2^60) 37 25 (mid w1 24) (c25)) c49 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix11
