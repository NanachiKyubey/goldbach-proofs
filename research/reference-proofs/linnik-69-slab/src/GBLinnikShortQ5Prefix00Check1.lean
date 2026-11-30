import GBLinnikShortQ5Prefix00Data
import GBLinnikShortQ5W0Data
namespace GBLinnikShortQ5Core.Prefix00
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check1 : checked (forward 1024 25 (2^60) 38 1 (start GBLinnikShortQ5Weights.w0 10) (init 2048 25 (2^49))) c13=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix00
