import GBLinnikHighQ1PilotS80
import GBLinnikHighQ1PilotS64
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem check80 : vecCheck (pairedBody (w3 W0) u64 16) u80=true := by decide +kernel
end GBLinnikHighQ1
