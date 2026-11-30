import GBLinnikShortQ5Prefix21Data
import GBLinnikShortQ5W2Data
namespace GBLinnikShortQ5Core.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check5 : checked (forward 1024 30 (2^60) 37 49 (mid GBLinnikShortQ5Weights.w2 12) c49) c61=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix21
