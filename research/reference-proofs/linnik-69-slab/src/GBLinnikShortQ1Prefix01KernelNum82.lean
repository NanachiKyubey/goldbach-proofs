import GBLinnikShortQ1Prefix01KernelData
import GBLinnikShortQ1KernelW0
import GBLinnikShortQ1KernelCaps
namespace GBLinnikShortQ1Raw.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num82 : terminal 512 31 37 75 (finish w0 6) w0 c75 ≤
    GBLinnikShortQ1Raw.momentCap 82 (0:Fin 4)*(2^60)*(2^60) := by decide +kernel
end GBLinnikShortQ1Raw.Prefix01
