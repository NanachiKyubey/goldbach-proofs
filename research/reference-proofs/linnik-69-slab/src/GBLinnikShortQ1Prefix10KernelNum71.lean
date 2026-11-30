import GBLinnikShortQ1Prefix10KernelData
import GBLinnikShortQ1KernelW1
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num71 : terminal 512 26 38 70 (finish w1 0) w1 c70 ≤
    GBLinnikShortQ1Raw.momentCap 71 (1:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix10
