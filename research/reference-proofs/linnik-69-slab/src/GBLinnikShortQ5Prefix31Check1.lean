import GBLinnikShortQ5Prefix31Data
import GBLinnikShortQ5W3Data
namespace GBLinnikShortQ5Core.Prefix31
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem check1 : checked (forward 1024 30 (2^60) 37 1 (start GBLinnikShortQ5Weights.w3 10) (init 2048 30 (2^49))) c13=true := by decide +kernel
end GBLinnikShortQ5Core.Prefix31
