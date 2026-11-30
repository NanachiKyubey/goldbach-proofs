import GBLinnikShortQ5Prefix21Data
import GBLinnikShortQ5W2Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num78 : terminal 1024 30 37 75 (finish GBLinnikShortQ5Weights.w2 2) GBLinnikShortQ5Weights.w2 c75 ≤ momentCap 78 (2:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix21
