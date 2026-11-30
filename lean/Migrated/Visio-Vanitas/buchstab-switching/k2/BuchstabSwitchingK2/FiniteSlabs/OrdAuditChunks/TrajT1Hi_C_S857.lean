import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D142
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D143

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_111_2 : addCountBin18.loopR c_110 111 (1 + cpref_111_1.length) cseg_111_2 cr_111_1 = c_111 := by decide +kernel
theorem cnonempty_111 : c_110.1.isEmpty = false := by decide
theorem crmax_111 : ((c_110.1.length - 1) / 111 == 0) = false := by decide
theorem ccoeffs_111 : binCountCoeffs18 (bins18For 1 111) ((c_110.1.length - 1) / 111) = cpref_111_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
