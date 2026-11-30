import GBLinnikHighQ1PilotS48
import GBLinnikHighQ1PilotS32
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem check48 : vecCheck (pairedBody (w3 W0) u32 16) u48=true := by decide +kernel
end GBLinnikHighQ1
