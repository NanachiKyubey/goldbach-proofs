import GBLinnikShortQ4Prefix20Data
import GBLinnikShortQ4W2Data
namespace GBLinnikShortQ4Core.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check1 : checked (forward 1024 25 (2^60) 38 1 (start GBLinnikShortQ4Weights.w2 10) (init 2048 25 (2^49))) c13=true := by decide +kernel
end GBLinnikShortQ4Core.Prefix20
