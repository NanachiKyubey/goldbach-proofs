import GBLinnikShortQ3Prefix01Data
import GBLinnikShortQ3W0Data
import GBLinnikShortQ3ScalarsData
namespace GBLinnikShortQ3Core.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num77 : terminal 1024 30 37 75 (finish GBLinnikShortQ3Weights.w0 1) GBLinnikShortQ3Weights.w0 c75 ≤ momentCap 77 (0:Fin 3)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ3Core.Prefix01
