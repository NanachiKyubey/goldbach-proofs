import GBLinnikHighQ4WideS1_32
import GBLinnikHighQ4WideS1_16
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1_32 : vecCheck (pairedBody (w3 W1) wide1_16 16) wide1_32=true := by decide +kernel
end GBLinnikHighQ4

