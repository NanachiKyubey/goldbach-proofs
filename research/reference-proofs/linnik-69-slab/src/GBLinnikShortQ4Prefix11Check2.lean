import GBLinnikShortQ4Prefix11Data
import GBLinnikShortQ4W1Data
namespace GBLinnikShortQ4Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check2 : checked (forward 1024 30 (2^60) 37 13 (mid GBLinnikShortQ4Weights.w1 12) c13) c25=true := by decide +kernel
end GBLinnikShortQ4Core.Prefix11
