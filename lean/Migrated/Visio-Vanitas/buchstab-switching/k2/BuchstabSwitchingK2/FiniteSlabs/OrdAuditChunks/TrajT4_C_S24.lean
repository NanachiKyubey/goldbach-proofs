import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_C_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem crstep_32_1 : addCountBin18.loopR c_31 32 (1 + cpref_32_0.length) cseg_32_1 cr_32_0 = c_32 := by decide +kernel
theorem cnonempty_32 : c_31.1.isEmpty = false := by decide
theorem crmax_32 : ((c_31.1.length - 1) / 32 == 0) = false := by decide
theorem ccoeffs_32 : binCountCoeffs18 (bins18For 4 32) ((c_31.1.length - 1) / 32) = cpref_32_1 := by decide +kernel

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
