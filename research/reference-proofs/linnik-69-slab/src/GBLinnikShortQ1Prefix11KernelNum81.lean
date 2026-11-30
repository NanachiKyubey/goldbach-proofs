import GBLinnikShortQ1Prefix11KernelData
import GBLinnikShortQ1KernelW1
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix11
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num81 : terminal 512 31 37 75 (finish w1 5) w1 c75 ≤
    GBLinnikShortQ1Raw.momentCap 81 (1:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix11
