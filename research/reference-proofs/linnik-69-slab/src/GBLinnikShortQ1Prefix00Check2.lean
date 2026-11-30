import GBLinnikShortQ1Prefix00Data
import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1ScalarData

namespace GBLinnikShortQ1Core.Prefix00
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check2 : (df 35 38 25 (midRows w0) c25).checked c49 = true := by decide +kernel
end GBLinnikShortQ1Core.Prefix00
