import GBLinnikShortQ1Prefix01Data
import GBLinnikShortQ1Prefix01KernelNum84
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData
namespace GBLinnikShortQ1Core.Prefix01
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num84 : smallMomentD 76 84 40 37 w0 c75 ≤
    momentCap 84 (0:Fin 4)*scale*scale := by
  have h := GBLinnikGuardedKernel.terminal_eq 512 31 37 75
    (GBLinnikGuardedKernel.finish GBLinnikShortQ1Raw.w0 8)
    GBLinnikShortQ1Raw.w0 GBLinnikShortQ1Raw.Prefix01.c75
  change _ = smallMomentD 76 84 40 37 w0 c75 at h
  rw [←h]
  exact GBLinnikShortQ1Raw.Prefix01.num84
end GBLinnikShortQ1Core.Prefix01
