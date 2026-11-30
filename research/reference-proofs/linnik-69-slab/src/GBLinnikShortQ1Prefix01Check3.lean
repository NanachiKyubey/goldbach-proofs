import GBLinnikShortQ1Prefix01Data
import GBLinnikShortQ1Prefix01KernelCheck3
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData
namespace GBLinnikShortQ1Core.Prefix01
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem check3 : (df 40 37 49 (preRows 76 w0) (c49)).checked c75 = true :=
  GBLinnikGuardedKernel.checked_forward 512 31 (2^60) 37 49 (GBLinnikGuardedKernel.mid GBLinnikShortQ1Raw.w0 26) GBLinnikShortQ1Raw.Prefix01.c49 GBLinnikShortQ1Raw.Prefix01.c75 GBLinnikShortQ1Raw.Prefix01.check3
end GBLinnikShortQ1Core.Prefix01
