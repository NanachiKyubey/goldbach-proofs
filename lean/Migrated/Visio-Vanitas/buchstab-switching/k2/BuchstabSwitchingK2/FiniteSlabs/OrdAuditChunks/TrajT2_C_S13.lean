import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_12_3 : addCountBin18.loopR c_11 12 (1 + cpref_12_2.length) cseg_12_3 cr_12_2 = c_12 := by decide +kernel
theorem cnonempty_12 : c_11.1.isEmpty = false := by decide
theorem crmax_12 : ((c_11.1.length - 1) / 12 == 0) = false := by decide
theorem ccoeffs_12 : binCountCoeffs18 (bins18For 2 12) ((c_11.1.length - 1) / 12) = cpref_12_3 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
