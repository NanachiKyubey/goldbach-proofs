import Goldbach.DoubleSieve2SignAuxCompute
import Goldbach.DoubleSieve2SignDataWords

set_option Elab.async false

namespace Goldbach.DS2Sign

set_option maxRecDepth 100000 in
theorem wfP : ds2TabWF tabP1 tabP2 tabP3 tabP4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wfM : ds2TabWF tabM1 tabM2 tabM3 tabM4 = true := by
  decide +kernel

end Goldbach.DS2Sign
