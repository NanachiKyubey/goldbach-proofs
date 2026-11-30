import GBLinnikShortQ1Prefix01Data
import GBLinnikShortQ1Prefix01KernelCheck2
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData
namespace GBLinnikShortQ1Core.Prefix01
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check2 : (df 40 37 25 (midRows w0) (c25)).checked c49 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 25 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w0 24) GBLinnikShortQ1Raw.Prefix01.c25 GBLinnikShortQ1Raw.Prefix01.c49 GBLinnikShortQ1Raw.Prefix01.check2
end GBLinnikShortQ1Core.Prefix01
