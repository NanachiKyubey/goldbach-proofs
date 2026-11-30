import GBLinnikHighQ1PilotS64
import GBLinnikHighQ1PilotS48
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem check64 : vecCheck (pairedBody (w3 W0) u48 16) u64=true := by decide +kernel
end GBLinnikHighQ1
