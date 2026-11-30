import GBLinnikShortQ4Prefix00Data
import GBLinnikShortQ4W0Data
namespace GBLinnikShortQ4Core.Prefix00
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check3 : checked (forward 1024 25 (2^60) 38 25 (mid GBLinnikShortQ4Weights.w0 12) c25) c37=true := by decide +kernel
end GBLinnikShortQ4Core.Prefix00
