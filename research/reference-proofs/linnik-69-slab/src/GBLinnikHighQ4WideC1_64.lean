import GBLinnikHighQ4WideS1_64
import GBLinnikHighQ4WideS1_48
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1_64 : vecCheck (pairedBody (w3 W1) wide1_48 16) wide1_64=true := by decide +kernel
end GBLinnikHighQ4

