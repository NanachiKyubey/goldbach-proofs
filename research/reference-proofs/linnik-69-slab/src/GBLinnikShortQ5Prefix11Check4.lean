import GBLinnikShortQ5Prefix11Data
import GBLinnikShortQ5W1Data
namespace GBLinnikShortQ5Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check4 : checked (forward 1024 30 (2^60) 37 37 (mid GBLinnikShortQ5Weights.w1 12) c37) c49=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix11
