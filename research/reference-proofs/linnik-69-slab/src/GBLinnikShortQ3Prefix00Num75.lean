import GBLinnikShortQ3Prefix00Data
import GBLinnikShortQ3W0Data
import GBLinnikShortQ3ScalarsData
namespace GBLinnikShortQ3Core.Prefix00
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num75 : terminal 1024 25 38 70 (finish GBLinnikShortQ3Weights.w0 4) GBLinnikShortQ3Weights.w0 c70 ≤ momentCap 75 (0:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ3Core.Prefix00
