import GBLinnikHighQ4WideS1_80
import GBLinnikHighQ4WideS1_64
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check1_80 : vecCheck (pairedBody (w3 W1) wide1_64 16) wide1_80=true := by decide +kernel
end GBLinnikHighQ4

