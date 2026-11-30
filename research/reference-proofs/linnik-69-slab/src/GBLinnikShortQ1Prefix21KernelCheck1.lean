import GBLinnikShortQ1Prefix21KernelData
import GBLinnikShortQ1KernelW2
namespace GBLinnikShortQ1Raw.Prefix21
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : checked (forward 512 31 (2^60) 37 1 (start w2 22) (init 1024 31 (2^50))) c25 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix21
