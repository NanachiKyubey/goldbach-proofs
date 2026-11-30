import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D106
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D107

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_53_5 : addCountBin18.loopR c_52 53 (1 + cpref_53_4.length) cseg_53_5 cr_53_4 = c_53 := by decide +kernel
theorem cnonempty_53 : c_52.1.isEmpty = false := by decide
theorem crmax_53 : ((c_52.1.length - 1) / 53 == 0) = false := by decide
theorem ccoeffs_53 : binCountCoeffs18 (bins18For 1 53) ((c_52.1.length - 1) / 53) = cpref_53_5 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
