import GBLinnikShortQ3Prefix11Data
import GBLinnikShortQ3W1Data
import GBLinnikShortQ3ScalarsData
namespace GBLinnikShortQ3Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num76 : terminal 1024 30 37 75 (finish GBLinnikShortQ3Weights.w1 0) GBLinnikShortQ3Weights.w1 c75 ≤ momentCap 76 (1:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ3Core.Prefix11
