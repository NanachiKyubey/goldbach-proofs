import GBLinnikHighQ1S1_64
import GBLinnikHighQ1S1_48
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem check1_64 : vecCheck (pairedBody (w3 W1) v1_48 16) v1_64=true := by decide +kernel
end GBLinnikHighQ1
