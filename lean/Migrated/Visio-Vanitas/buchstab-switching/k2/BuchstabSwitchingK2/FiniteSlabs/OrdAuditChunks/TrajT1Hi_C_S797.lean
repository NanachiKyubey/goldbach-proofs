import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D132
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D133

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_91_2 : addCountBin18.loopR c_90 91 (1 + cpref_91_1.length) cseg_91_2 cr_91_1 = c_91 := by decide +kernel
theorem cnonempty_91 : c_90.1.isEmpty = false := by decide
theorem crmax_91 : ((c_90.1.length - 1) / 91 == 0) = false := by decide
theorem ccoeffs_91 : binCountCoeffs18 (bins18For 1 91) ((c_90.1.length - 1) / 91) = cpref_91_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
