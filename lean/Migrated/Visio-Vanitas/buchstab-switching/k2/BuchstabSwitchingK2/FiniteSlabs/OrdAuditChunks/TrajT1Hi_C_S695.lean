import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D115
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D116

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_63_4 : addCountBin18.loopR c_62 63 (1 + cpref_63_3.length) cseg_63_4 cr_63_3 = c_63 := by decide +kernel
theorem cnonempty_63 : c_62.1.isEmpty = false := by decide
theorem crmax_63 : ((c_62.1.length - 1) / 63 == 0) = false := by decide
theorem ccoeffs_63 : binCountCoeffs18 (bins18For 1 63) ((c_62.1.length - 1) / 63) = cpref_63_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
