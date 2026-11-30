import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_Segs
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D130
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT1Hi_C_D131

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT1Hi

theorem crstep_87_2 : addCountBin18.loopR c_86 87 (1 + cpref_87_1.length) cseg_87_2 cr_87_1 = c_87 := by decide +kernel
theorem cnonempty_87 : c_86.1.isEmpty = false := by decide
theorem crmax_87 : ((c_86.1.length - 1) / 87 == 0) = false := by decide
theorem ccoeffs_87 : binCountCoeffs18 (bins18For 1 87) ((c_86.1.length - 1) / 87) = cpref_87_2 := by decide +kernel

end TrajT1Hi
end BuchstabSwitchingK2.FiniteSlabs
