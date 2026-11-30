import GBLinnikShortQ4Prefix11Data
import GBLinnikShortQ4W1Data
import GBLinnikShortQ4MomentCaps
namespace GBLinnikShortQ4Core.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num84 : terminal 1024 30 37 75 (finish GBLinnikShortQ4Weights.w1 8) GBLinnikShortQ4Weights.w1 c75 ≤ momentCap 84 (1:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ4Core.Prefix11
