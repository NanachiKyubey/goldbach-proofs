import GBLinnikShortQ2Prefix11Data
import GBLinnikShortQ2W1
import GBLinnikShortQ2Scalars
import GBLinnikShortQ2PrefixDirect
namespace GBLinnikShortQ2Core.Prefix11
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1 : (ff 40 37 1 (startRows w1) (rootMass 40)).checked c25 = true := by
  erw [← ffD_eq (len_start (show w1.length=1024 by decide)) (uniformMass_shape _ _ _)]
  decide +kernel
end GBLinnikShortQ2Core.Prefix11
