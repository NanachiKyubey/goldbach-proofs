import GBLinnikShortQ2Prefix20Data
import GBLinnikShortQ2W2
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix20
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check3 : (ff 35 38 49 (preRows 71 GBLinnikShortQ2Weights.w2) c49).checked c70 = true := by
  erw [← ffD_eq (len_pre (show GBLinnikShortQ2Weights.w2.length=1024 by decide)) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix20
