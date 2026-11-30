import GBLinnikShortQ2Prefix01Data
import GBLinnikShortQ2W0
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix01
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem num77 : smallMoment 76 77 40 37 w0 c75 ≤ momentCap 77 (0:Fin 3)*scale*scale := by
  rw [← smallMomentD_eq (show w0.length=1024 by decide) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix01
