import GBLinnikShortQ4Prefix01Data
import GBLinnikShortQ4W0Data
import GBLinnikShortQ4MomentCaps
namespace GBLinnikShortQ4Core.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num76 : terminal 1024 30 37 75 (finish GBLinnikShortQ4Weights.w0 0) GBLinnikShortQ4Weights.w0 c75 ≤ momentCap 76 (0:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ4Core.Prefix01
