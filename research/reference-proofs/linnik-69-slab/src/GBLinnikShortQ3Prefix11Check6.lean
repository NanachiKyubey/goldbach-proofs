import GBLinnikShortQ3Prefix11Data
import GBLinnikShortQ3W1Data
namespace GBLinnikShortQ3Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check6 : checked (forward 1024 30 (2^60) 37 61 (mid GBLinnikShortQ3Weights.w1 14) c61) c75=true := by decide +kernel
end GBLinnikShortQ3Core.Prefix11
