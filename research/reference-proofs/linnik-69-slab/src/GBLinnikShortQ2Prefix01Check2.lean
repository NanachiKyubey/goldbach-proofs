import GBLinnikShortQ2Prefix01Data
import GBLinnikShortQ2W0
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix01
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check2 : (ff 40 37 25 (midRows w0) c25).checked c49 = true := by
  erw [← ffD_eq (len_mid (show w0.length=1024 by decide)) (by decide)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix01
