import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D109
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D110

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_56_4 : addCountBin18.loopR c_55 56 (1 + cpref_56_3.length) cseg_56_4 cr_56_3 = c_56 := by decide +kernel
theorem cnonempty_56 : c_55.1.isEmpty = false := by decide
theorem crmax_56 : ((c_55.1.length - 1) / 56 == 0) = false := by decide
theorem ccoeffs_56 : binCountCoeffs18 (bins18For 1 56) ((c_55.1.length - 1) / 56) = cpref_56_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
