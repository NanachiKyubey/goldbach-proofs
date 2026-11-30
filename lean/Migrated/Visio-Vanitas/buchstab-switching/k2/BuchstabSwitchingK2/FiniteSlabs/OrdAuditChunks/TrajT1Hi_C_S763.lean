import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D126
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D127

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_80_3 : addCountBin18.loopR c_79 80 (1 + cpref_80_2.length) cseg_80_3 cr_80_2 = c_80 := by decide +kernel
theorem cnonempty_80 : c_79.1.isEmpty = false := by decide
theorem crmax_80 : ((c_79.1.length - 1) / 80 == 0) = false := by decide
theorem ccoeffs_80 : binCountCoeffs18 (bins18For 1 80) ((c_79.1.length - 1) / 80) = cpref_80_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
