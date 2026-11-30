import GBLinnikShortQ5Prefix10Data
import GBLinnikShortQ5W1Data
namespace GBLinnikShortQ5Core.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check6 : checked (forward 1024 25 (2^60) 38 61 (mid GBLinnikShortQ5Weights.w1 9) c61) c70=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix10
