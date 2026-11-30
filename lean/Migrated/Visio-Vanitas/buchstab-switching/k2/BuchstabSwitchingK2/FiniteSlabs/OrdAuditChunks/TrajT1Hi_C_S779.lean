import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D129
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_85_2 : addCountBin18.loopR c_84 85 (1 + cpref_85_1.length) cseg_85_2 cr_85_1 = c_85 := by decide +kernel
theorem cnonempty_85 : c_84.1.isEmpty = false := by decide
theorem crmax_85 : ((c_84.1.length - 1) / 85 == 0) = false := by decide
theorem ccoeffs_85 : binCountCoeffs18 (bins18For 1 85) ((c_84.1.length - 1) / 85) = cpref_85_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
