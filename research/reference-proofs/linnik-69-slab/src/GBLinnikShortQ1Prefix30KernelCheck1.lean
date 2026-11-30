import GBLinnikShortQ1Prefix30KernelData
import GBLinnikShortQ1KernelW3
namespace GBLinnikShortQ1Raw.Prefix30
open GBLinnikGuardedKernel
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : checked (forward 512 26 (2^60) 38 1 (start w3 22) (init 1024 26 (2^50))) c25 = true := by decide +kernel
end GBLinnikShortQ1Raw.Prefix30
