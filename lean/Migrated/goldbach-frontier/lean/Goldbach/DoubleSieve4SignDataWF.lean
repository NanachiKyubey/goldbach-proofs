import Goldbach.DoubleSieve4SignAuxSplitCompute
import Goldbach.DoubleSieve4SignDataWords

set_option Elab.async false

namespace Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wfP : ds4TabWF tabP1 tabP2 tabP3 tabP4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wfM : ds4TabWF tabM1 tabM2 tabM3 tabM4 = true := by
  decide +kernel

end Goldbach.DS4Sign
