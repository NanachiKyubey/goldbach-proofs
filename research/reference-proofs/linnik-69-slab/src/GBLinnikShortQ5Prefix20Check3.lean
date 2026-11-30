import GBLinnikShortQ5Prefix20Data
import GBLinnikShortQ5W2Data
namespace GBLinnikShortQ5Core.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check3 : checked (forward 1024 25 (2^60) 38 25 (mid GBLinnikShortQ5Weights.w2 12) c25) c37=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix20
