import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D116
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D117

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_65_3 : addCountBin18.loopR c_64 65 (1 + cpref_65_2.length) cseg_65_3 cr_65_2 = c_65 := by decide +kernel
theorem cnonempty_65 : c_64.1.isEmpty = false := by decide
theorem crmax_65 : ((c_64.1.length - 1) / 65 == 0) = false := by decide
theorem ccoeffs_65 : binCountCoeffs18 (bins18For 1 65) ((c_64.1.length - 1) / 65) = cpref_65_3 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
