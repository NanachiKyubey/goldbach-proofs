import GBLinnikShortQ2Prefix00Data
import GBLinnikShortQ2W0
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix00
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1 : (ff 35 38 1 (startRows w0) (rootMass 35)).checked c25 = true := by
  erw [← ffD_eq (len_start (show w0.length=1024 by decide)) (uniformMass_shape _ _ _)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix00
