import GBLinnikShortQ3Prefix00Data
import GBLinnikShortQ3W0Data
namespace GBLinnikShortQ3Core.Prefix00
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check6 : checked (forward 1024 25 (2^60) 38 61 (mid GBLinnikShortQ3Weights.w0 9) c61) c70=true := by decide +kernel
end GBLinnikShortQ3Core.Prefix00
