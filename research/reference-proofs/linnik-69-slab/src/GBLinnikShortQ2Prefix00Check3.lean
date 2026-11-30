import GBLinnikShortQ2Prefix00Data
import GBLinnikShortQ2W0
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix00
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check3 : (ff 35 38 49 (preRows 71 w0) c49).checked c70 = true := by
  erw [← ffD_eq (len_pre (show w0.length=1024 by decide)) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix00
