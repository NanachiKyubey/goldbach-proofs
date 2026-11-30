import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Lo_C_D1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Lo

theorem crstep_6_5 : addCountBin18.loopR c_5 6 (1 + cpref_6_4.length) cseg_6_5 cr_6_4 = c_6 := by decide +kernel
theorem cnonempty_6 : c_5.1.isEmpty = false := by decide
theorem crmax_6 : ((c_5.1.length - 1) / 6 == 0) = false := by decide
theorem ccoeffs_6 : binCountCoeffs18 (bins18For 1 6) ((c_5.1.length - 1) / 6) = cpref_6_5 := by decide +kernel

end TrajT1Lo
end BuchstabSwitchingK2.FiniteSlabs
