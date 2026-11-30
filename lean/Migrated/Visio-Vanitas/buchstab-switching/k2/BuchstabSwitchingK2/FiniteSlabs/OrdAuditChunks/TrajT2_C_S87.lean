import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT2_C_D7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT2

theorem crstep_35_1 : addCountBin18.loopR c_34 35 (1 + cpref_35_0.length) cseg_35_1 cr_35_0 = c_35 := by decide +kernel
theorem cnonempty_35 : c_34.1.isEmpty = false := by decide
theorem crmax_35 : ((c_34.1.length - 1) / 35 == 0) = false := by decide
theorem ccoeffs_35 : binCountCoeffs18 (bins18For 2 35) ((c_34.1.length - 1) / 35) = cpref_35_1 := by decide +kernel

end TrajT2
end BuchstabSwitchingK2.FiniteSlabs
