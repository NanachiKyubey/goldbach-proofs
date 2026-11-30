import GBLinnikHighQ4WideS1_128
import GBLinnikHighQ4WideS1_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1_128 : vecCheck (pairedBody (w3 W1) wide1_112 16) wide1_128=true := by decide +kernel
end GBLinnikHighQ4

