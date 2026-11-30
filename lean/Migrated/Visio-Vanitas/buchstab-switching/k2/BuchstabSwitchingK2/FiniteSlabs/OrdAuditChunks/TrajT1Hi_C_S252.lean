import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D38
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D42

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_14_21 : addCountBin18.loopR c_13 14 (1 + cpref_14_20.length) cseg_14_21 cr_14_20 = c_14 := by decide +kernel
theorem cnonempty_14 : c_13.1.isEmpty = false := by decide
theorem crmax_14 : ((c_13.1.length - 1) / 14 == 0) = false := by decide
theorem ccoeffs_14 : binCountCoeffs18 (bins18For 1 14) ((c_13.1.length - 1) / 14) = cpref_14_21 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
