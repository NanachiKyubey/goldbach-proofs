import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D138
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D139

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_103_2 : addCountBin18.loopR c_102 103 (1 + cpref_103_1.length) cseg_103_2 cr_103_1 = c_103 := by decide +kernel
theorem cnonempty_103 : c_102.1.isEmpty = false := by decide
theorem crmax_103 : ((c_102.1.length - 1) / 103 == 0) = false := by decide
theorem ccoeffs_103 : binCountCoeffs18 (bins18For 1 103) ((c_102.1.length - 1) / 103) = cpref_103_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
