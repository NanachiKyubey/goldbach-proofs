import GBLinnikShortQ1Prefix01Data
import GBLinnikShortQ1Prefix01KernelCheck1
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData
namespace GBLinnikShortQ1Core.Prefix01
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check1 : (df 40 37 1 (startRows w0) (rootMass 40)).checked c25 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 1 (GBLinnikGuardedKernel.start GBLinnikShortQ1Raw.w0 22) (GBLinnikGuardedKernel.init 1024 31 (2^50)) GBLinnikShortQ1Raw.Prefix01.c25 GBLinnikShortQ1Raw.Prefix01.check1
end GBLinnikShortQ1Core.Prefix01
