import GBLinnikShortQ1Prefix00Data
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData
namespace GBLinnikShortQ1Core.Prefix00
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 45000
set_option maxHeartbeats 0
theorem num73 : smallMomentD 71 73 35 38 w0 c70 ≤
    momentCap 73 (0:Fin 4)*scale*scale := by decide +kernel
end GBLinnikShortQ1Core.Prefix00
