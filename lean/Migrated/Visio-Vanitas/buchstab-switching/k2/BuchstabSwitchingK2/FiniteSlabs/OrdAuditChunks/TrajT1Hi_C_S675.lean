import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D111
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D112

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_59_4 : addCountBin18.loopR c_58 59 (1 + cpref_59_3.length) cseg_59_4 cr_59_3 = c_59 := by decide +kernel
theorem cnonempty_59 : c_58.1.isEmpty = false := by decide
theorem crmax_59 : ((c_58.1.length - 1) / 59 == 0) = false := by decide
theorem ccoeffs_59 : binCountCoeffs18 (bins18For 1 59) ((c_58.1.length - 1) / 59) = cpref_59_4 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
