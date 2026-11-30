import GBLinnikShortQ4Prefix10Data
import GBLinnikShortQ4W1Data
import GBLinnikShortQ4MomentCaps
namespace GBLinnikShortQ4Core.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num73 : terminal 1024 25 38 70 (finish GBLinnikShortQ4Weights.w1 2) GBLinnikShortQ4Weights.w1 c70 ≤ momentCap 73 (1:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ4Core.Prefix10
