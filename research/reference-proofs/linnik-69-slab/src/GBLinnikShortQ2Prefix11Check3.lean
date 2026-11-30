import GBLinnikShortQ2Prefix11Data
import GBLinnikShortQ2W1
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix11
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check3 : (ff 40 37 49 (preRows 76 w1) c49).checked c75 = true := by
  erw [← ffD_eq (len_pre (show w1.length=1024 by decide)) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix11
