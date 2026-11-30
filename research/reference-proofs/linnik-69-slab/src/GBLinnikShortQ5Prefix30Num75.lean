import GBLinnikShortQ5Prefix30Data
import GBLinnikShortQ5W3Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix30
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num75 : terminal 1024 25 38 70 (finish GBLinnikShortQ5Weights.w3 4) GBLinnikShortQ5Weights.w3 c70 ≤ momentCap 75 (3:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix30
