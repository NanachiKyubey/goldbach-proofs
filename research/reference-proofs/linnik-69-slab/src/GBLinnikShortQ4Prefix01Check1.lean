import GBLinnikShortQ4Prefix01Data
import GBLinnikShortQ4W0Data
namespace GBLinnikShortQ4Core.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check1 : checked (forward 1024 30 (2^60) 37 1 (start GBLinnikShortQ4Weights.w0 10) (init 2048 30 (2^49))) c13=true := by decide +kernel
end GBLinnikShortQ4Core.Prefix01
