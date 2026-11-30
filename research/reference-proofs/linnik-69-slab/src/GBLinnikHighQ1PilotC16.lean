import GBLinnikHighQ1PilotS16
import GBLinnikHighQ1PilotS0
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem check16 : vecCheck (pairedBody (w3 W0) u0 16) u16=true := by decide +kernel
end GBLinnikHighQ1
