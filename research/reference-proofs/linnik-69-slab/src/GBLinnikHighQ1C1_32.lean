import GBLinnikHighQ1S1_32
import GBLinnikHighQ1S1_16
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem check1_32 : vecCheck (pairedBody (w3 W1) v1_16 16) v1_32=true := by decide +kernel
end GBLinnikHighQ1
