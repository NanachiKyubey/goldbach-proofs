import GBLinnikShortQ1Prefix30KernelData
import GBLinnikShortQ1KernelW3
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix30
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num75 : terminal 512 26 38 70 (finish w3 4) w3 c70 ≤
    GBLinnikShortQ1Raw.momentCap 75 (3:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix30
