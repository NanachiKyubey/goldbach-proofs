import GBLinnikShortQ4Prefix20Data
import GBLinnikShortQ4W2Data
namespace GBLinnikShortQ4Core.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check6 : checked (forward 1024 25 (2^60) 38 61 (mid GBLinnikShortQ4Weights.w2 9) c61) c70=true := by decide +kernel
end GBLinnikShortQ4Core.Prefix20
