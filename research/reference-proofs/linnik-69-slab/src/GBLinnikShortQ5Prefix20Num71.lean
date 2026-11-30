import GBLinnikShortQ5Prefix20Data
import GBLinnikShortQ5W2Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num71 : terminal 1024 25 38 70 (finish GBLinnikShortQ5Weights.w2 0) GBLinnikShortQ5Weights.w2 c70 ≤ momentCap 71 (2:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix20
