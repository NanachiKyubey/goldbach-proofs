import GBLinnikShortQ3Prefix00Data
import GBLinnikShortQ3W0Data
namespace GBLinnikShortQ3Core.Prefix00
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check4 : checked (forward 1024 25 (2^60) 38 37 (mid GBLinnikShortQ3Weights.w0 12) c37) c49=true := by decide +kernel
end GBLinnikShortQ3Core.Prefix00
