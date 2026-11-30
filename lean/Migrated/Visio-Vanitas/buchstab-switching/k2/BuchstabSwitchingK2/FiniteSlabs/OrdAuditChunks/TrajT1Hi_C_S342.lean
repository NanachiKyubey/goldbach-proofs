import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D54
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D57

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_19_15 : addCountBin18.loopR c_18 19 (1 + cpref_19_14.length) cseg_19_15 cr_19_14 = c_19 := by decide +kernel
theorem cnonempty_19 : c_18.1.isEmpty = false := by decide
theorem crmax_19 : ((c_18.1.length - 1) / 19 == 0) = false := by decide
theorem ccoeffs_19 : binCountCoeffs18 (bins18For 1 19) ((c_18.1.length - 1) / 19) = cpref_19_15 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
