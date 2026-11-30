import GBLinnikShortQ5Prefix21Data
import GBLinnikShortQ5W2Data
namespace GBLinnikShortQ5Core.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check6 : checked (forward 1024 30 (2^60) 37 61 (mid GBLinnikShortQ5Weights.w2 14) c61) c75=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix21
