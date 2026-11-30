import GBLinnikShortQ2Prefix10Data
import GBLinnikShortQ2W1
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix10
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem num72 : smallMoment 71 72 35 38 w1 c70 ≤ momentCap 72 (1:Fin 3)*scale*scale := by
  rw [← smallMomentD_eq (show w1.length=1024 by decide) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix10
