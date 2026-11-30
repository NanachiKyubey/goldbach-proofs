import GBLinnikShortQ1Prefix10KernelData
import GBLinnikShortQ1KernelW1
namespace GBLinnikShortQ1Raw.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check2 : checked (forward 512 26 (2^60) 38 25 (mid w1 24) (c25)) c49 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix10
