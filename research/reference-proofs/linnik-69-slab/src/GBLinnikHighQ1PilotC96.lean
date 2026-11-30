import GBLinnikHighQ1PilotS96
import GBLinnikHighQ1PilotS80
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem check96 : vecCheck (pairedBody (w3 W0) u80 16) u96=true := by decide +kernel
end GBLinnikHighQ1
