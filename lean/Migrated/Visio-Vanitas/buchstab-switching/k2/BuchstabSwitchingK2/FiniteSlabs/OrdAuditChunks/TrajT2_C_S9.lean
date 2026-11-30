import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_11_2 : addCountBin18.loopR c_10 11 (1 + cpref_11_1.length) cseg_11_2 cr_11_1 = c_11 := by decide +kernel
theorem cnonempty_11 : c_10.1.isEmpty = false := by decide
theorem crmax_11 : ((c_10.1.length - 1) / 11 == 0) = false := by decide
theorem ccoeffs_11 : binCountCoeffs18 (bins18For 2 11) ((c_10.1.length - 1) / 11) = cpref_11_2 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
