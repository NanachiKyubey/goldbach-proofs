import GBLinnikShortQ2Prefix11Data
import GBLinnikShortQ2W1
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix11
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem num79 : smallMoment 76 79 40 37 w1 c75 ≤ momentCap 79 (1:Fin 3)*scale*scale := by
  rw [← smallMomentD_eq (show w1.length=1024 by decide) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix11
