import GBLinnikShortQ1Prefix00Data
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData

namespace GBLinnikShortQ1Core.Prefix00
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1 : (df 35 38 1 (startRows w0) (rootMass 35)).checked c25 = true := by decide +kernel
end GBLinnikShortQ1Core.Prefix00
