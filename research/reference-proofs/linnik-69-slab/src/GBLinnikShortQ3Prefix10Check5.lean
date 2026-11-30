import GBLinnikShortQ3Prefix10Data
import GBLinnikShortQ3W1Data
namespace GBLinnikShortQ3Core.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check5 : checked (forward 1024 25 (2^60) 38 49 (mid GBLinnikShortQ3Weights.w1 12) c49) c61=true := by decide +kernel
end GBLinnikShortQ3Core.Prefix10
