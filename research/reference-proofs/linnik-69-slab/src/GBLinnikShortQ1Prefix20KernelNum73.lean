import GBLinnikShortQ1Prefix20KernelData
import GBLinnikShortQ1KernelW2
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix20
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num73 : terminal 512 26 38 70 (finish w2 2) w2 c70 ≤
    GBLinnikShortQ1Raw.momentCap 73 (2:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix20
