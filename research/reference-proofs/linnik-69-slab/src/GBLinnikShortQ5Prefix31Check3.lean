import GBLinnikShortQ5Prefix31Data
import GBLinnikShortQ5W3Data
namespace GBLinnikShortQ5Core.Prefix31
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check3 : checked (forward 1024 30 (2^60) 37 25 (mid GBLinnikShortQ5Weights.w3 12) c25) c37=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix31
