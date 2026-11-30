import GBLinnikShortQ5Prefix11Data
import GBLinnikShortQ5W1Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num82 : terminal 1024 30 37 75 (finish GBLinnikShortQ5Weights.w1 6) GBLinnikShortQ5Weights.w1 c75 ≤ momentCap 82 (1:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix11
