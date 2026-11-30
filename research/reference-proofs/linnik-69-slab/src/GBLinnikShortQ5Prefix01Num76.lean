import GBLinnikShortQ5Prefix01Data
import GBLinnikShortQ5W0Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num76 : terminal 1024 30 37 75 (finish GBLinnikShortQ5Weights.w0 0) GBLinnikShortQ5Weights.w0 c75 ≤ momentCap 76 (0:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix01
