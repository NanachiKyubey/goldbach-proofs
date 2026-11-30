import GBLinnikShortQ5Prefix30Data
import GBLinnikShortQ5W3Data
namespace GBLinnikShortQ5Core.Prefix30
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check3 : checked (forward 1024 25 (2^60) 38 25 (mid GBLinnikShortQ5Weights.w3 12) c25) c37=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix30
