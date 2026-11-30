import GBLinnikShortQ5Prefix00Data
import GBLinnikShortQ5W0Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix00
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num74 : terminal 1024 25 38 70 (finish GBLinnikShortQ5Weights.w0 3) GBLinnikShortQ5Weights.w0 c70 ≤ momentCap 74 (0:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix00
