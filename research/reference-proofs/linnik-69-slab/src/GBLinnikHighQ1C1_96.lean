import GBLinnikHighQ1S1_96
import GBLinnikHighQ1S1_80
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem check1_96 : vecCheck (pairedBody (w3 W1) v1_80 16) v1_96=true := by decide +kernel
end GBLinnikHighQ1
