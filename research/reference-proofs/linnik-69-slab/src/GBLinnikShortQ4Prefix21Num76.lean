import GBLinnikShortQ4Prefix21Data
import GBLinnikShortQ4W2Data
import GBLinnikShortQ4MomentCaps
namespace GBLinnikShortQ4Core.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num76 : terminal 1024 30 37 75 (finish GBLinnikShortQ4Weights.w2 0) GBLinnikShortQ4Weights.w2 c75 ≤ momentCap 76 (2:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ4Core.Prefix21
