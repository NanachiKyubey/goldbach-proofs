import GBLinnikShortQ1Prefix10KernelData
import GBLinnikShortQ1KernelW1
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix10
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num75 : terminal 512 26 38 70 (finish w1 4) w1 c70 ≤
    GBLinnikShortQ1Raw.momentCap 75 (1:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix10
