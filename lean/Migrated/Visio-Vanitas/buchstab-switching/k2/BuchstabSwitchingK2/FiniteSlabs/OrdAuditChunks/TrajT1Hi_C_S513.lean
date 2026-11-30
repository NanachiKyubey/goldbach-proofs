import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D84
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D85

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_34_8 : addCountBin18.loopR c_33 34 (1 + cpref_34_7.length) cseg_34_8 cr_34_7 = c_34 := by decide +kernel
theorem cnonempty_34 : c_33.1.isEmpty = false := by decide
theorem crmax_34 : ((c_33.1.length - 1) / 34 == 0) = false := by decide
theorem ccoeffs_34 : binCountCoeffs18 (bins18For 1 34) ((c_33.1.length - 1) / 34) = cpref_34_8 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
