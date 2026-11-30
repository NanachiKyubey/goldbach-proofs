import GBLinnikShortQ2Prefix20Data
import GBLinnikShortQ2W2
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix20
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1 : (ff 35 38 1 (startRows GBLinnikShortQ2Weights.w2) (rootMass 35)).checked c25 = true := by
  erw [← ffD_eq (len_start (show GBLinnikShortQ2Weights.w2.length=1024 by decide)) (uniformMass_shape _ _ _)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix20
