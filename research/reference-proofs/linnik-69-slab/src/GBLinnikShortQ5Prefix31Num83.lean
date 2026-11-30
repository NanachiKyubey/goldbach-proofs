import GBLinnikShortQ5Prefix31Data
import GBLinnikShortQ5W3Data
import GBLinnikShortQ5ScalarsData
namespace GBLinnikShortQ5Core.Prefix31
open GBLinnikGuardedKernel
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem num83 : terminal 1024 30 37 75 (finish GBLinnikShortQ5Weights.w3 7) GBLinnikShortQ5Weights.w3 c75 ≤ momentCap 83 (3:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ5Core.Prefix31
