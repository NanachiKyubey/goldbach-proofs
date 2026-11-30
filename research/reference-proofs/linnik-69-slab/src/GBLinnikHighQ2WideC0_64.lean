import GBLinnikHighQ2WideS0_64
import GBLinnikHighQ2WideS0_32
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check0_64 : vecCheck (pairedBody (w3 W0) wide0_32 32) wide0_64=true := by decide +kernel
end GBLinnikHighQ2

