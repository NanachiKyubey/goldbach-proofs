import GBLinnikShortQ3Prefix11Data
import GBLinnikShortQ3W1Data
namespace GBLinnikShortQ3Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check1 : checked (forward 1024 30 (2^60) 37 1 (start GBLinnikShortQ3Weights.w1 10) (init 2048 30 (2^49))) c13=true := by decide +kernel
end GBLinnikShortQ3Core.Prefix11
