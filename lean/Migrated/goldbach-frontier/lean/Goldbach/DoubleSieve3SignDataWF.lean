import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wfP : ds3TabWF tabP1 tabP2 tabP3 tabP4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wfM : ds3TabWF tabM1 tabM2 tabM3 tabM4 = true := by
  decide +kernel

end Goldbach.DS3Sign
