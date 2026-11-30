import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D81
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D82

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_32_8 : addCountBin18.loopR c_31 32 (1 + cpref_32_7.length) cseg_32_8 cr_32_7 = c_32 := by decide +kernel
theorem cnonempty_32 : c_31.1.isEmpty = false := by decide
theorem crmax_32 : ((c_31.1.length - 1) / 32 == 0) = false := by decide
theorem ccoeffs_32 : binCountCoeffs18 (bins18For 1 32) ((c_31.1.length - 1) / 32) = cpref_32_8 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
