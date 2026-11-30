import GBLinnikHighQ2WideS1_96
import GBLinnikHighQ2WideS1_64
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1_96 : vecCheck (pairedBody (w3 W1) wide1_64 32) wide1_96=true := by decide +kernel
end GBLinnikHighQ2

