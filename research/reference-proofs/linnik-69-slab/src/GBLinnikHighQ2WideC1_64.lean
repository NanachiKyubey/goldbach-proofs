import GBLinnikHighQ2WideS1_64
import GBLinnikHighQ2WideS1_32
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1_64 : vecCheck (pairedBody (w3 W1) wide1_32 32) wide1_64=true := by decide +kernel
end GBLinnikHighQ2

