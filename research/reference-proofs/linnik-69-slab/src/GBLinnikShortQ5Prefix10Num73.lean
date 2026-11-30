import GBLinnikShortQ5Prefix10Data
import GBLinnikShortQ5W1Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num73 : terminal 1024 25 38 70 (finish GBLinnikShortQ5Weights.w1 2) GBLinnikShortQ5Weights.w1 c70 ≤ momentCap 73 (1:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix10
