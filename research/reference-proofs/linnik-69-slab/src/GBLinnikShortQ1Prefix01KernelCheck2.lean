import GBLinnikShortQ1Prefix01KernelData
import GBLinnikShortQ1KernelW0
namespace GBLinnikShortQ1Raw.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check2 : checked (forward 512 31 (2^60) 37 25 (mid w0 24) (c25)) c49 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix01
