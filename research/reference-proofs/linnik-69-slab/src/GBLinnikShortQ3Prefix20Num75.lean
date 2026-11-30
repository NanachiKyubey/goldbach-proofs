import GBLinnikShortQ3Prefix20Data
import GBLinnikShortQ3W2Data
import GBLinnikShortQ3ScalarsData
namespace GBLinnikShortQ3Core.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num75 : terminal 1024 25 38 70 (finish GBLinnikShortQ3Weights.w2 4) GBLinnikShortQ3Weights.w2 c70 ≤ momentCap 75 (2:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ3Core.Prefix20
