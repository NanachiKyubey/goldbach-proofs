import GBLinnikShortQ1Prefix01KernelData
import GBLinnikShortQ1KernelW0
namespace GBLinnikShortQ1Raw.Prefix01
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : checked (forward 512 31 (2^60) 37 1 (start w0 22) (init 1024 31 (2^50))) c25 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix01
