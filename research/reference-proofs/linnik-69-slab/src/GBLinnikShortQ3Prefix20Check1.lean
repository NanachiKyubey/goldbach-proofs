import GBLinnikShortQ3Prefix20Data
import GBLinnikShortQ3W2Data
namespace GBLinnikShortQ3Core.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check1 : checked (forward 1024 25 (2^60) 38 1 (start GBLinnikShortQ3Weights.w2 10) (init 2048 25 (2^49))) c13=true := by decide +kernel
end GBLinnikShortQ3Core.Prefix20
