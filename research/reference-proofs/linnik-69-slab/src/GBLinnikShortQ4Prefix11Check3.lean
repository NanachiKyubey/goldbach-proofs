import GBLinnikShortQ4Prefix11Data
import GBLinnikShortQ4W1Data
namespace GBLinnikShortQ4Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check3 : checked (forward 1024 30 (2^60) 37 25 (mid GBLinnikShortQ4Weights.w1 12) c25) c37=true := by decide +kernel
end GBLinnikShortQ4Core.Prefix11
