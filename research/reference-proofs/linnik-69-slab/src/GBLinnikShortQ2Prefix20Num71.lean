import GBLinnikShortQ2Prefix20Data
import GBLinnikShortQ2W2
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix20
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem num71 : smallMoment 71 71 35 38 GBLinnikShortQ2Weights.w2 c70 ≤ momentCap 71 (2:Fin 3)*scale*scale := by
  rw [← smallMomentD_eq (show GBLinnikShortQ2Weights.w2.length=1024 by decide) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix20
