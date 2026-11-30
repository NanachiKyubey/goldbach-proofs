import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D164

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_174_1 : addCountBin18.loopR c_173 174 (1 + cpref_174_0.length) cseg_174_1 cr_174_0 = c_174 := by decide +kernel
theorem cnonempty_174 : c_173.1.isEmpty = false := by decide
theorem crmax_174 : ((c_173.1.length - 1) / 174 == 0) = false := by decide
theorem ccoeffs_174 : binCountCoeffs18 (bins18For 1 174) ((c_173.1.length - 1) / 174) = cpref_174_1 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
