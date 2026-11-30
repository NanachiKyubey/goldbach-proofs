import GBLinnikShortQ1Prefix21KernelData
import GBLinnikShortQ1KernelW2
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num78 : terminal 512 31 37 75 (finish w2 2) w2 c75 ≤
    GBLinnikShortQ1Raw.momentCap 78 (2:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix21
